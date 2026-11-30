--
--  Common.lean
--
module

public import Lean
public meta import Lean

universe u v

/-- `SubType tSub tSuper`: values of `tSub` coerce into `tSuper`.  Generated for each
constituent of a type sum (of any universes), and can be declared by hand (e.g. for type
aliases). -/
public class SubType (tSub: Sort u) (tSuper: Sort v) extends Coe tSub tSuper

public instance PolySubType {α: Type u → Type v} {β γ: Type u} [i: SubType β γ] [f: Functor α] :
    SubType (α β) (α γ) where
  coe x := f.map i.coe x

public meta section

namespace LeanToolkit

open Lean Meta Lean.Elab.Term

structure TracedConstructor where
  name:        Name
  type:        Option Expr
  source:      InductiveVal
  extraParams: Nat
  deriving Inhabited

/-- A type sum `type := source₁ |+ … |+ sourceₙ`: the (fully qualified) sum type and
its constructors, each traced back to the constituent it comes from. -/
structure SuperType where
  type: Expr
  cs: List TracedConstructor
  deriving Inhabited

/-- The constituent types of the sum. -/
def SuperType.sources (s: SuperType): List Name :=
  (s.cs.map (·.source.name)).eraseDups

/-
  Registries, persisted in `.olean` files so that sums and composed functions can be
  used from other files:

  * `superTypesExt`: the type sums declared with `inductive T := A |+ B`;
  * `subfunctionExt`: ⟨constituent function, composed function⟩ pairs declared with
    `fn`.
-/
initialize superTypesExt: SimplePersistentEnvExtension SuperType (List SuperType) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => e :: s
    addImportedFn := fun as => as.foldl (fun s a => a.toList ++ s) [] }

initialize subfunctionExt: SimplePersistentEnvExtension (Name × Name) (List (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => e :: s
    addImportedFn := fun as => as.foldl (fun s a => a.toList ++ s) [] }

def addSuperType (t: Expr) (cs: List TracedConstructor): MetaM Unit :=
  modifyEnv (superTypesExt.addEntry · (SuperType.mk t cs))

def getSuperTypes [Monad m] [MonadEnv m]: m (List SuperType) := do
  return superTypesExt.getState (← getEnv)

def findSuperType (t: Expr): MetaM (Option SuperType) := do
  (← getSuperTypes).findM? λ x ↦ isDefEq x.type t

/-- The sum whose type is the constant `n`. -/
def findSuperTypeByName [Monad m] [MonadEnv m] (n: Name): m (Option SuperType) := do
  return (← getSuperTypes).find? (·.type.constName? == some n)

def getSubFunctions [Monad m] [MonadEnv m]: m (List (Name × Name)) := do
  return subfunctionExt.getState (← getEnv)

def getExplicitParamTypes (e: Expr): (List Expr × Expr) :=
  match e with
  | .forallE _ t b bi =>
        let (o, r) := getExplicitParamTypes b
        if bi.isImplicit then (o, r) else (t :: o, r)
  | _ => ([], e)

def sameHead: Expr → Expr → Bool
| (Expr.app a _), (Expr.app b _) => sameHead a b
| Expr.app (Expr.const a _) _, Expr.const b _ => a == b
| Expr.const a _, Expr.app (Expr.const b _) _ => a == b
| a, b => a == b

def isRecursiveConstructor(c: TracedConstructor): Bool :=
  match c.type with
  | none => false
  | some t =>
      let (as, r) := getExplicitParamTypes t
      -- a field `x : T` or `x : A₁ → … → T` (a reflexive field) of the type itself
      as.any λ a ↦ sameHead a.getForallBody r

def constantInfo2Constructor (ci': Option ConstantInfo): TermElabM Constructor := do
  match ci' with
  | some ci =>
      let cs := ci.name.components
      let n := dite (cs ≠ []) (λ ne ↦ List.getLast cs ne) (λ _ ↦ Name.anonymous)
      return (Constructor.mk n ci.type)
  | _ => throwError "not a ConstantInfo object"

def fillinBVars (e: Expr) (bvars: Array Name) : Expr :=
  e.replace λ e' ↦
    match e' with
    | .bvar n =>
        if let some i := bvars[n]? then
          some <| .const i []
        else
          none
    | _ => none

def getInductiveVal(typ: Name): TermElabM InductiveVal := do
  let env ← getEnv
  let i := env.find? typ
  match i with
  | some j  => return j.inductiveVal!
  | _       => throwError m!"{typ} is not an inductive value."

def toParams
  (e: Expr)
  (bvars: Array Name)
  (ignoreImplicit: Bool := true) :
TermElabM (List (Name × Expr × BinderInfo) × Expr) := do
  match e with
  | .forallE n t b bi => do
    let bvars' := if bi.isImplicit then bvars else bvars.insertIdx 0 n
    let b' ← toParams b bvars'
    let r :=
      if ignoreImplicit && bi.isImplicit then
        b'
      else
        ⟨ ⟨n, fillinBVars t bvars, bi⟩ :: b'.fst, fillinBVars b bvars'⟩
    return r
  | _ => return ⟨ [], fillinBVars e bvars⟩

/-- A name usable as a plain identifier in generated syntax: `n` itself if it is an
accessible atomic name not in `used`, otherwise `n` (or `base`) with a numeric suffix. -/
def saneName (n: Name) (used: Array Name) (base: Name := `x): Name := Id.run do
  let ok (n: Name) := !n.isAnonymous && !n.hasMacroScopes && !n.isInternal &&
    n.isAtomic && !used.contains n && n != `_
  if ok n then return n
  let n' := n.eraseMacroScopes
  let base := if !n'.isAnonymous && !n'.isInternal && n'.isAtomic && n' != `_ then n' else base
  if ok base then return base
  let mut i := 1
  while !ok (base.appendIndexAfter i) do i := i + 1
  return base.appendIndexAfter i

/-- Like `forallTelescope`, but every bound variable gets a distinct, accessible user
name (avoiding `used`), so that delaborated terms mentioning them can be pasted into
generated syntax next to binders of the same names. -/
def namedTelescope {n: Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n]
    (type: Expr) (used: Array Name)
    (k: Array Expr → Expr → n α) (maxArgs: Option Nat := none): n α :=
  go 10000 type #[] used
where
  go (fuel: Nat) (type: Expr) (xs: Array Expr) (used: Array Name): n α := do
    match fuel with
    | 0 => k xs type
    | fuel + 1 =>
      if maxArgs == some xs.size then return ← k xs type
      match ← (whnfR type : MetaM Expr) with
      | .forallE n d b bi =>
          let n' := saneName n used
          withLocalDecl n' bi d λ x ↦
            go fuel (b.instantiate1 x) (xs.push x) (used.push n')
      | type => k xs type

/-- Replace constants by name (keeping their universe levels). -/
def renameConsts (e: Expr) (m: List (Name × Name)): Expr :=
  e.replace λ e' ↦ match e' with
    | .const n us => (m.lookup n).map (Expr.const · us)
    | _ => none

/-- The renaming that maps each constituent of the sum `s` (and its constructors) to
the sum (and its constructors). -/
def SuperType.nameMap (s: SuperType): List (Name × Name) := Id.run do
  let some st := s.type.constName? | return []
  let mut m := s.sources.map (·, st)
  for c in s.cs do
    m := (c.source.name ++ c.name, st ++ c.name) :: m
  return m

end LeanToolkit
