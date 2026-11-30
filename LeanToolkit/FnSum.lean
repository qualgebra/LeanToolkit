--
--  FnSum.lean
--
--  Summing up functions over the constituents of a type sum.
--
--    fnsum f binders* : type := f₁ |+ … |+ fₙ  alts*
--
--  defines `f` over the sum `S := T₁ |+ … |+ Tₙ` by pattern matching on its first
--  explicit argument of type `S` (the discriminant, at any position).  Each `fᵢ` is a
--  function over `Tᵢ` whose arguments are some of those of `f`, in the same order and
--  with the same types up to `Tᵢ ↦ S` (and the same explicitness), and whose result
--  type is that of `f`.  E.g. a propositional `Sat (L : S → Set P) : S → T₁ P → Prop`
--  composes into `Sat (R : S → S → Prop) (L : S → Set P) : S → S P → Prop`.  The
--  arguments that `fᵢ` does not take are passed along unchanged in its recursive calls.
--
--  The alternatives `alts` (`| pattern => rhs`, matching the discriminant) come first;
--  the cases of the constructors they do not cover entirely (with a pattern whose
--  arguments are all variables or `_`) are then generated from the `fᵢ`, so that
--  alternatives with nested patterns (where features interact) take precedence:
--
--  * for a definition `fᵢ`, by inlining its own case (from its unfolding equation
--    `fᵢ.eq_def`), with the recursive calls to `fᵢ` turned into calls to `f`;
--  * for a theorem `fᵢ` (which has no unfolding equation), by calling `fᵢ` on the
--    corresponding constructor of `Tᵢ`; this only works for the non-recursive
--    constructors, the recursive ones must be given in `alts`.
--
--  The other arguments of `f` can be named in `binders` and are then in scope in
--  `alts`.  With a single `f₁`, `f` is a copy of `f₁` at the new type.
--
module

public import LeanToolkit.Common
public import LeanToolkit.Subtype
public import LeanToolkit.Coe
public meta import LeanToolkit.Common
public meta import LeanToolkit.Subtype
public meta import LeanToolkit.Coe

public meta section

namespace LeanToolkit

open Lean Lean.Meta Elab Command Lean.Elab.Term
open Lean.Parser.Term Lean.Parser.Command

-- syntactic category for summing functions
declare_syntax_cat functions

abbrev altT := Lean.Parser.Term.matchAlt

syntax (name := singletonFn) ident: functions
syntax (name := funSum) functions " |+ " functions : functions

private partial def getFnIdents: TSyntax `functions → Array Ident
| `(functions| $i:ident) => #[i]
| `(functions| $l:functions |+ $r:functions) => getFnIdents l ++ getFnIdents r
| _ => #[]

/-- Where an argument of a constituent function comes from: an argument of the composed
function (its position, and whether the constituent's argument is explicit), or, for an
implicit argument the composed function does not have, a value found by unification. -/
inductive ArgSrc where
  | var (j: Nat) (explicit: Bool)
  | val (e: Expr)
  deriving Inhabited

def ArgSrc.pos? : ArgSrc → Option Nat
  | .var j _ => some j
  | .val _ => none

/-- A constituent function: its name, its type, the position of its discriminant and
the constituent type it matches on. -/
structure Fn where
  name: Name
  type: Expr
  disc: Nat
  source: Name
  /-- where each argument of the function comes from -/
  args: Array ArgSrc := #[]
  deriving Inhabited

/-- How the arguments of the function type `t` are taken from the arguments `xs` of the
composed function, whose result type (after `xs`) is `ret`: each argument of `t` is an
argument of `xs` with the same type and explicitness, in increasing order, or, if
implicit, is solved by unification (e.g. `{S : Type}` with `S := ℕ`); `none` if there
is no such choice or the result types differ. -/
partial def matchArgs (t: Expr) (xs: Array Expr) (ret: Expr):
    MetaM (Option (Array ArgSrc)) := do
  let some acc ← go t 0 #[] | return none
  let acc ← acc.mapM λ
    | .val e => return ArgSrc.val (← instantiateMVars e)
    | a => return a
  if acc.any λ | .val e => e.hasExprMVar | _ => false then return none
  return some acc
where
  go (t: Expr) (j: Nat) (acc: Array ArgSrc): MetaM (Option (Array ArgSrc)) := do
    match ← whnfR t with
    | .forallE _ d b bi =>
      for h: k in [j:xs.size] do
        let xd ← xs[k].fvarId!.getDecl
        if xd.binderInfo.isExplicit == bi.isExplicit then
          let st ← saveState
          if ← isDefEq d xd.type then
            if let some r ← go (b.instantiate1 xs[k]) (k + 1) (acc.push (.var k bi.isExplicit)) then
              return some r
          st.restore
      -- an implicit argument that the composed function does not have
      if !bi.isExplicit then
        let st ← saveState
        let m ← mkFreshExprMVar d
        if let some r ← go (b.instantiate1 m) j (acc.push (.val m)) then return some r
        st.restore
      return none
    | t => if ← isDefEq t ret then return some acc else return none

/-- The position of the first explicit argument whose type is an application of one of
the inductive types accepted by `target`, and that type. -/
def findDisc (type: Expr) (target: Name → Bool): MetaM (Option (Nat × Name)) :=
  forallTelescope type λ xs _ ↦ do
    for h: i in [:xs.size] do
      let d ← xs[i].fvarId!.getDecl
      if d.binderInfo.isExplicit then
        if let some n := d.type.getAppFn.constName? then
          if target n then return some (i, n)
    return none

/-- The number of variables bound by `binders`. -/
def countBinders (binders: TSyntaxArray ``bracketedBinder): TermElabM Nat :=
  elabBinders binders λ xs ↦ pure xs.size

/-- Delaborate `e` so that it re-elaborates in another context: full constant names,
no field notation. -/
def delabPortable (e: Expr): MetaM Term :=
  withOptions (λ o ↦ o.setBool `pp.fullNames true |>.setBool `pp.fieldNotation false) do
    PrettyPrinter.delab e

/-- `@c _ … _ x₁ … xₖ`, with `numParams` placeholders for the type parameters. -/
def mkCtorTerm (c: Name) (numParams: Nat) (fields: Array Name): TermElabM Term := do
  if numParams + fields.size == 0 then return mkIdent c
  let ps ← (Array.range numParams).mapM λ _ ↦ `(_)
  let fs: Array Term := fields.map λ n ↦ mkIdent n
  `(@$(mkIdent c) $(ps ++ fs)*)

/-- One match alternative of the composed function `full` (written `rec` in its body)
of type `type`, for the constructor `c` of the sum `s`, taken from the constituent
function `f`.  `xs` are the arguments of the composed function, `disc` the position of
the discriminant among them. -/
def genAlt (inline: Bool) (rec: Name) (recType: Expr) (s: SuperType) (subs: List (Name × Name))
    (xs: Array Expr) (disc: Nat) (f: Fn) (c: TracedConstructor):
    TermElabM (TSyntax ``matchAlt) := do
  let some st := s.type.constName? | throwError "fnsum: bad sum type {s.type}"
  let subC := c.source.name ++ c.name
  let compC := st ++ c.name
  let subInfo ← getConstInfoCtor subC
  let discT ← inferType xs[disc]!
  let us := discT.getAppFn.constLevels!
  let params := discT.getAppArgs.extract 0 subInfo.numParams
  let ctorT ← instantiateForall (← instantiateTypeLevelParams subInfo.toConstantVal us) params
  let used ← xs.mapM λ x ↦ do return (← x.fvarId!.getDecl).userName
  namedTelescope ctorT (used.push rec) (maxArgs := some subInfo.numFields) λ ys _ ↦ do
    let fieldNames ← ys.mapM λ y ↦ do return (← y.fvarId!.getDecl).userName
    let pat ← mkCtorTerm compC subInfo.numParams fieldNames
    let subTerm ← mkCtorTerm subC subInfo.numParams fieldNames
    if !inline then
      -- `@f _ … x … (@Tᵢ.c _ ys) …`
      let args ← f.args.mapM λ
        | .var j explicit => do
          if j == disc then return subTerm
          if explicit then return (mkIdent (← xs[j]!.fvarId!.getDecl).userName : Term)
          `(_)
        | .val _ => `(_)
      let rhs ← `(@$(mkIdent f.name) $args*)
      `(matchAltExpr| | $pat => $rhs)
    else
      -- inline `f`'s own case for `c`, turning calls to `f` into calls to `rec`
      let fInfo ← getConstInfo f.name
      let some eqn ← getUnfoldEqnFor? f.name (nonRec := true)
        | throwError "fnsum: {f.name} has no unfolding equation (is it a theorem?); \
            give the {c.name} case explicitly"
      let fLevels := fInfo.levelParams.map mkLevelParam
      let ctorApp := mkAppN (mkConst subC us) (params ++ ys)
      let args := f.args.map λ
        | .var j _ => if j == disc then ctorApp else xs[j]!
        | .val e => e
      let eqT ← instantiateForall (← inferType (mkConst eqn fLevels)) args
      let some (_, _, rhs) := eqT.eq?
        | throwError "fnsum: unexpected unfolding equation {eqT}"
      -- reduce the `match`es on the constructor, wherever they are in the body
      let rhs ← Meta.transform rhs.headBeta (post := λ e ↦ do
        match ← reduceMatcher? e with
        | .reduced e' => return .visit e'.headBeta
        | _ => return .continue)
      withLocalDeclD rec recType λ recV ↦ do
        -- a call `f a₁ … aₖ` becomes a call of the composed function, with the arguments
        -- that `f` does not take passed along unchanged
        let k := f.args.size
        let rhs ← Meta.transform rhs (post := λ e ↦ do
          if e.getAppFn.isConstOf f.name && e.getAppNumArgs ≥ k then
            let as := e.getAppArgs
            let mut full := xs
            for h: i in [:k] do
              if let .var j _ := f.args[i] then full := full.set! j as[i]!
            return .done (mkAppN (mkAppN recV full) (as.extract k as.size))
          return .continue)
        let rhs ← if (rhs.find? (·.isConstOf f.name)).isNone then pure rhs
          else if f.args.map (·.pos?) == (Array.range xs.size).map some then
            pure (rhs.replace λ e ↦ if e.isConstOf f.name then some recV else none)
          else throwError "fnsum: {f.name} is not fully applied in its case for {c.name}"
        let rhs := renameConsts rhs subs
        let rhsStx ← delabPortable rhs
        `(matchAltExpr| | $pat => $rhsStx)

/-- The constructor a pattern matches (by its last name component), or `none` for a
pattern that is not a constructor application (a variable, `_`, …). -/
partial def patternHead? (p: Syntax): Option Name :=
  if p.isOfKind ``Lean.Parser.Term.paren || p.isOfKind ``Lean.Parser.Term.explicit then
    patternHead? p[1]
  else if p.isOfKind ``Lean.Parser.Term.app then patternHead? p[0]
  else if p.isOfKind ``Lean.Parser.Term.dotIdent then some p[1].getId
  else if p.isIdent then some p.getId
  else none

/-- The arguments of a constructor pattern `c a₁ … aₙ` (or `(c a₁ … aₙ)`, `@c a₁ … aₙ`). -/
partial def patternArgs (p: Syntax): Array Syntax :=
  if p.isOfKind ``Lean.Parser.Term.paren then patternArgs p[1]
  else if p.isOfKind ``Lean.Parser.Term.app then p[1].getArgs
  else #[]

/-- Does the identifier `n` resolve to a constructor? -/
def isCtorName (n: Name): TermElabM Bool := do
  let env ← getEnv
  return (← resolveGlobalName n).any λ (c, _) ↦ (env.find? c).any (·.isCtor)

/-- Does the pattern `p` match anything (`_`, or a variable)? -/
partial def isCatchAll (p: Syntax): TermElabM Bool := do
  if p.isOfKind ``Lean.Parser.Term.hole then return true
  if p.isOfKind ``Lean.Parser.Term.paren then return ← isCatchAll p[1]
  if p.isIdent then return !(← isCtorName p.getId)
  return false

/-- The constructors (among `ctors`, by short name) whose cases the alternatives `as`
cover entirely (with a pattern `c x₁ … xₙ` whose arguments all match anything), and
whether one of the alternatives matches anything.  A constructor whose case the
alternatives only cover in part (nested patterns, e.g. where features interact) is not
covered: its generated case, after the alternatives, handles the rest. -/
def coveredCtors (ctors: List Name) (as: TSyntaxArray ``matchAlt):
    TermElabM (Array Name × Bool) := do
  let mut covered := #[]
  let mut catchAll := false
  for a in as do
    -- `| p₁ | p₂ … => rhs`, each `pᵢ` a single pattern (one discriminant)
    for ps in a.raw[1].getSepArgs do
      for p in ps.getSepArgs.extract 0 1 do
        if ← isCatchAll p then catchAll := true; continue
        let some n := patternHead? p | continue
        let some c := n.componentsRev.head? | continue
        if ctors.contains c && (← (patternArgs p).allM isCatchAll) then
          covered := covered.push c
  return (covered, catchAll)

def elabFn (mods: TSyntax ``declModifiers) (d: Ident) (sig': TSyntax ``optDeclSig)
    (fs': TSyntax `functions) (as: TSyntaxArray ``matchAlt) : CommandElabM Unit := do
  let lhs := d.getId
  let full := (← getCurrNamespace) ++ lhs

  let (params', some ret) := expandOptDeclSig sig' | throwError "Function return type missing."
  let params: TSyntaxArray ``bracketedBinder := TSyntaxArray.mk params'.getArgs
  let ret: Term := ⟨ret⟩
  let sig ← if params.isEmpty then pure ret else `(∀ $params:bracketedBinder*, $ret)

  let fnames ← liftCoreM <| (getFnIdents fs').mapM realizeGlobalConstNoOverloadWithInfo
  let fnames := fnames.toList.eraseDups
  for f in fnames do addFnPair f full

  if let [f] := fnames then
    if let .defnInfo info ← getConstInfo f then
      -- a single definition: copy it at the new type
      let body ← liftTermElabM <| delabPortable info.value
      elabCommand (← `($mods:declModifiers def $d : $sig := $body))
      return

  let cmd ← liftTermElabM do
    let expectedType ← instantiateMVars (← elabType sig)
    let headerCount ← countBinders params
    let sums ← getSuperTypes
    let some (disc, st) ← findDisc expectedType (λ n ↦ sums.any (·.type.constName? == some n))
      | throwError "fnsum: no argument of {expectedType} is a type sum"
    let some s ← findSuperTypeByName st | throwError "Type {st} is not a super-type."

    -- the constituent functions, and their discriminants
    let instSubs := (← findSubTypes).toList
    -- a constituent function may have been composed into several functions: prefer the
    -- composite that the expected type mentions
    let mentioned := expectedType.getUsedConstants
    let subFns := (← getSubFunctions).filter (·.1 ∉ fnames)
    let subFns := subFns.map λ (g, h) ↦
      (g, (subFns.find? λ (g', h') ↦ g' == g && mentioned.contains h').map (·.2) |>.getD h)
    let nameMap := s.nameMap ++ instSubs ++ subFns

    namedTelescope expectedType #[lhs] λ xs retT ↦ do
      let fns ← fnames.mapM λ f ↦ do
        let t := (← getConstInfo f).type
        let some (i, src) ← findDisc t (s.sources.contains ·)
          | throwError "fnsum: {f} does not take an argument of a constituent of {st}"
        let some args ← matchArgs (renameConsts t nameMap) xs retT
          | throwError "Incompatible function types:{indentExpr t}\nand{indentExpr expectedType}\n\
              The arguments of {f} must be some of those of {lhs}, in the same order, and \
              its result type that of {lhs}."
        if args[i]?.bind (·.pos?) != some disc then
          throwError "fnsum: the discriminant of {f} is not that of {lhs}"
        return { name := f, type := t, disc := i, source := src, args := args : Fn }
      for h: j in [headerCount:xs.size] do
        unless (← xs[j].fvarId!.getDecl).binderInfo.isExplicit do
          throwError "fnsum: implicit arguments must be named before the colon"
      -- the cases not given by the alternatives are generated: inlined from a
      -- definition's unfolding equation, or (for a theorem) a call
      let (covered, catchAll) ← coveredCtors (s.cs.map (·.name)) as
      let cs := if catchAll then [] else s.cs.filter (·.name ∉ covered)
      let alts ← cs.toArray.mapM λ c ↦ do
        let some f := fns.find? (·.source == c.source.name)
          | throwError "fnsum: no function for the constructors of {c.source.name}"
        let hasEqn := (← getUnfoldEqnFor? f.name (nonRec := true)).isSome
        genAlt (hasEqn || isRecursiveConstructor c) lhs expectedType s nameMap xs disc f c
      -- the alternatives given by hand come first: the generated cases complete them
      let alts := as ++ alts
      let name (x: Expr) : MetaM Ident := do return mkIdent (← x.fvarId!.getDecl).userName
      let discId ← name xs[disc]!
      let post: Array Ident ← (xs.extract headerCount xs.size).mapM λ x ↦ name x
      let post: Array (TSyntax ``funBinder) := post.map λ (i: Ident) ↦ ⟨i.raw⟩
      let body ← if post.isEmpty then `(match $discId:ident with $alts:matchAlt*)
        else `(fun $post* => match $discId:ident with $alts:matchAlt*)
      -- a function into `Prop` is a theorem
      if ← isProp expectedType then
        `($mods:declModifiers theorem $d $params:bracketedBinder* : $ret := $body)
      else
        `($mods:declModifiers def $d $params:bracketedBinder* : $ret := $body)
  elabCommand cmd

syntax (name := fnCmd) declModifiers "fnsum " ident optDeclSig " := " functions altT* : command

/-- `mods fnsum d sig := fs alts*`, by position (`fnsum` is at position 1). -/
@[command_elab fnCmd] def elabFnCmd : CommandElab := λ stx ↦
  elabFn ⟨stx[0]⟩ ⟨stx[2]⟩ ⟨stx[3]⟩ ⟨stx[5]⟩ (stx[6].getArgs.map (⟨·⟩))

end LeanToolkit
