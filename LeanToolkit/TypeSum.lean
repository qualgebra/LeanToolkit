/-
  TypeSum.lean

  A syntactic extension for summing up inductive types.
-/
module

public import LeanToolkit.Common
public import LeanToolkit.Coe
public import LeanToolkit.Subtype
public meta import LeanToolkit.Common
public meta import LeanToolkit.Coe
public meta import LeanToolkit.Subtype

public meta section

namespace LeanToolkit

open Lean Lean.Meta Elab Command
open Lean.Elab.Term
open Lean.Parser.Command

/-
  Given a type t, rename any occurrence of any of the sum constituents to the name of the sum type,
  and any occurrence of a name of a subtype to the name of its corresponding super-type.
-/
private def adjustType
  (t: Expr)
  (lhs: Name)
  (types: List InductiveVal)
  (subs: Array (Name × Name))
: TermElabM Expr := do
  let env ← getEnv
  return Expr.replace
    (λ e ↦
        match e.constName? with
        | some n' =>
            if (types.map (ConstantVal.name ∘ InductiveVal.toConstantVal)).elem n' then
              some (mkConst lhs)
            else
              match types.find? (λ n ↦ n.toConstantVal.name.isPrefixOf n') with
              | some t => some (Lean.mkConst (n'.replacePrefix t.toConstantVal.name lhs))
              | none => generalizeSubType env n' subs.toList
        | none =>
            none
    ) t


private def countExtraArgs (full part: Expr): TermElabM Nat := do
  let (full', _) ← toParams full #[]
  let (part', _) ← toParams part #[]
  if full'.length ≥ part'.length then
    return full'.length - part'.length
  else
    throwError m!"types {full} and {part} are incompatible."

private def getTypeDeltas
  (expectedType: Expr)
  (types: List InductiveVal)
  (lhs: Name)
  (subs: Array (Name × Name))
: TermElabM (List Nat) := do
  let ts ← types.mapM (λ x ↦ adjustType x.type lhs types subs)
  let r  ← ts.mapM (λ x ↦ countExtraArgs expectedType x)
  return r


private def checkTypeCompat
  (types: List InductiveVal)
  (lhs: Name)
  (subs: Array (Name × Name))
: TermElabM Expr := do
  match types with
  | [] => throwError m!"empty list of types"
  | t :: ts =>
      let t ← adjustType t.type lhs types subs
      if ts.isEmpty then return t
      else
        let e ← checkTypeCompat ts lhs subs
        if ← isDefEq t e
        then return e
        else throwError m!"{t} and {e} are different types."

private def concatConstructors
  (css: List (List TracedConstructor))
: TermElabM (List TracedConstructor) := do
  match css with
  | [] => return []
  | cs :: css' =>
      let mut result: List TracedConstructor := cs
      let c₂ ← concatConstructors css'
      for c in c₂ do
        if let some c' := result.find? (λ c'' ↦ c.name == c''.name) then
          if c.type != c'.type then
            throwError "constructors of same name and mismatching types"
        else result := result.append [c]
      return result

private def getCtors (typ : InductiveVal × Nat): TermElabM (List TracedConstructor) := do
  let env ← getEnv
  let ci := List.map (λ c ↦ (env.find? c)) typ.1.ctors
  let cs ← List.mapM constantInfo2Constructor ci
  return List.map (λ c ↦ ⟨c.name, some c.type, typ.1, typ.2⟩) cs

def adjustConstructorType (name: Name) (e: Expr) (extraArgs: Nat): Expr :=
  if extraArgs = 0 then e else
    let dontCare := .const (Name.mkStr1 "_") []
    e.replace λ x ↦
      match x with
      | .app (.const n us) e' =>
          if (n == name) then
            some <| .app (.app (.const n us) dontCare)
                         (adjustConstructorType name e' (extraArgs -1))
          else
            none
      | _ => none

--
--  implementation of the type sum elaborator
--
def typeSumImp
  (ts: List InductiveVal)
  (expectedType?: Option Expr)
  (lhs:Name):
TermElabM (List TracedConstructor × Expr) := do
  let mut e: Expr := .const (Name.anonymous) []
  let mut deltas: List Nat := ts.map (λ _ ↦ 0)

  -- subtypes
  let subs ← findSubTypes

  match expectedType? with
    | some t =>
        deltas ← getTypeDeltas t ts lhs subs
        e := t
    | none =>
      e ← checkTypeCompat ts lhs subs

  if deltas.isEmpty then throwError "Incompatible types"

  let css ← (List.zip ts deltas).mapM getCtors

  let cs' ← concatConstructors css
  let cObjs ← List.mapM (
    λ n ↦ do
      let r := n.type
      --logInfo m!"discarding return: {n.type} - {r}"
      let t' ←
        (match r with
        | some r' => do
                      let x ← adjustType r' lhs ts subs
                      return (some x)
        | none => return none)
      --logInfo m!"adjusted {n.type} to {t'}"
      let t' := match t' with
                | some t => adjustConstructorType lhs t n.extraParams
                | none => t'
      return TracedConstructor.mk n.name t' n.source n.extraParams) cs'

  return ⟨cObjs, e⟩

-- syntactic category for summing types
declare_syntax_cat types

syntax (name := singleton) ident: types
syntax (name := typeSum) types " |+ " types : types

/-
  resolveTypeName

  resolve a type name given current namespace context
-/
private def resolveTypeName (n: Name): TermElabM (List Name) := do
  let ns ← Lean.resolveGlobalName n
  --logInfo m!"resolved names: {ns}"
  let result ← ns.findM? λ (n, _) ↦ isInductive n
  if result.isNone then
    throwError m!"{n} is not an inductive type"
  else
    return result.toList.map Prod.fst

/-
  helper function for turning the constituent type names
  into a list of names
-/
private partial def getTypeVals': TSyntax `types → TermElabM (List Name)
| `(types| $i:ident) => do
    resolveTypeName i.getId
      -- let ns ← Lean.resolveGlobalName i.getId
      -- logInfo m!"resolved names: {ns}"
      -- if (← isInductive i.getId) then
      --   return [i.getId]
      -- else
      --   throwError m!"{i.getId} is not inductive."
| `(types| $l:types |+ $r:types) => do
      let x ← getTypeVals' l
      let y ← getTypeVals' r
       return x ++ y
| _ => return  []

def getTypeVals(cs: TSyntax `types): TermElabM (List InductiveVal) := do
  let ns ← getTypeVals' cs
  let ns' := List.eraseDups ns
  ns'.mapM getInductiveVal

/-- The binders of a constructor type, with distinct accessible names, without
reducing it (it mentions the sum, which is not declared yet). -/
partial def ctorTelescope (t: Expr) (xs: Array Expr) (used: Array Name)
    (k: Array Expr → Expr → TermElabM α): TermElabM α :=
  match t with
  | .forallE n d b bi =>
    let n' := saneName n used
    withLocalDecl n' bi d λ x ↦ ctorTelescope (b.instantiate1 x) (xs.push x) (used.push n') k
  | t => k xs t

/-- A doc comment node carrying `doc`. -/
def mkDocCommentStx (doc: String): TSyntax ``Lean.Parser.Command.docComment :=
  ⟨mkNode ``Lean.Parser.Command.docComment #[mkAtom "/--", mkAtom (doc.trimAscii.toString ++ " -/")]⟩

--
--  elaborator for type sum syntax
--
--  `inductive T := A |+ B | extra… deriving …` declares `T` with the constructors of
--  `A` and `B` (and the extra ones), keeping the constituents' constructor doc
--  comments.  Modifiers (doc comment, attributes, visibility) go on `T`.
--
elab mods:declModifiers "inductive " d:ident sig':optDeclSig " := " cs':types
    explicitCs:ctor* der:optDeriving : command => do
  let cs := cs'
  let lhs := d.getId
  let full := (← getCurrNamespace) ++ lhs

  let (_, optSig) := expandOptDeclSig sig'
  let expectedType ← optSig.bindM
    (λ s ↦ do pure <| some (← liftTermElabM <| elabType s))

  let ts ← liftTermElabM <| getTypeVals cs

  let ⟨cObjs, e⟩ ← liftTermElabM <| typeSumImp ts expectedType lhs
  let env ← getEnv
  let cStx ← cObjs.mapM (λ c ↦ do
        let stx: TSyntax ``ctor ← match c.type with
          | some t' => liftTermElabM do
              -- the fields as named binders, so that the constituents' field names are
              -- kept (an arrow would give them all the same inaccessible name)
              ctorTelescope t' #[] #[] λ xs r ↦ do
                let bs ← xs.mapM λ x ↦ do
                  let d ← x.fvarId!.getDecl
                  let n := mkIdent d.userName
                  let ty ← PrettyPrinter.delab d.type
                  match d.binderInfo with
                  | .implicit => `(bracketedBinder| {$n : $ty})
                  | .strictImplicit => `(bracketedBinder| ⦃$n : $ty⦄)
                  | .instImplicit => `(bracketedBinder| [$n : $ty])
                  | .default => `(bracketedBinder| ($n : $ty))
                let r ← PrettyPrinter.delab r
                `(ctor| |$(mkIdent c.name):ident $bs:bracketedBinder* : $r:term)
          | none => `(ctor| |$(mkIdent c.name):ident)
        match ← findDocString? env (c.source.name ++ c.name) with
        | some doc => pure ⟨stx.raw.setArg 0 (mkNullNode #[mkDocCommentStx doc])⟩
        | none => pure stx)

  let cStx := cStx.toArray ++ explicitCs
  let e' ← liftTermElabM <| PrettyPrinter.delab e
  let cmd ← `($mods:declModifiers inductive $(mkIdent lhs) : $e' $cStx:ctor* $der:optDeriving)
  elabCommand cmd

  -- the sum is registered under its full name, so it can be found from other namespaces
  -- and files
  let rn := fun (x: Expr) ↦ x.replace λ y ↦ if y.isConstOf lhs then some (mkConst full) else none
  let cObjs := cObjs.map λ c ↦ { c with type := c.type.map rn }
  liftTermElabM <| addSuperType (Expr.const full []) cObjs

  let propType ← liftTermElabM <| isPropFormerType e
  if !propType then
    genCoeInst lhs full e cObjs

end LeanToolkit
