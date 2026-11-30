module

public import LeanToolkit.Common
public meta import LeanToolkit.Common

public meta section

namespace LeanToolkit

open Lean Elab Command Lean.Meta Lean.Elab.Term
open Lean.Parser.Term
open Lean.Parser.Command
open Meta
open Std

-- returns two arrays: array of arg names, and a corresponding array of arg types
partial def typeToArgs'(t?: Option Expr) (ctxt:Array Name): CommandElabM (Array Name × Array Expr) := do --(TSyntaxArray `ident × TSyntaxArray `term) := do
  --logInfo m!"cntxt: {ctxt}"
  match t? with
  | some t =>
      match t with
      | .forallE n t b bi =>
          if bi.isExplicit then
            let n' ← if n.isAnonymous then mkFreshBinderName else pure n
            let t' := fillinBVars t ctxt
            let r ← typeToArgs' (some b) (ctxt.insertIdx 0 n')
            return (r.1.push n', r.2.push t')
          else
            typeToArgs' (some b) (ctxt.insertIdx 0 n)
      | _ => return (#[], #[])
  | none => return (#[], #[])

def typeToArgs (t?: Option Expr): CommandElabM (Array Name × Array Expr) := do
  let (a,b) ← typeToArgs' t? #[]
  return (a.reverse, b.reverse)

/-- `CoeDep Super (Super.c x…) Sub`: the constructor `c` of the sum, applied to any
arguments, coerces back into the constituent `Sub` it comes from.  The instance binds
every argument of the constructor (type parameters and indices included). -/
def genCoeDepInst (composite full t: Name) (ctr: TracedConstructor) : CommandElabM Unit := do
  let instName := mkIdent <| (((`coeDep).append composite).append ctr.name).append t
  let ctorT := ctr.type.getD (mkConst full)
  let cmd ← liftTermElabM <| namedTelescope ctorT #[] λ xs resT => do
    let binders ← xs.mapM λ x => do
      let d ← x.fvarId!.getDecl
      `(bracketedBinder| {$(mkIdent d.userName) : $(← PrettyPrinter.delab d.type)})
    let args ← xs.mapM λ x => do return mkIdent (← x.fvarId!.getDecl).userName
    let superT ← PrettyPrinter.delab resT
    let subT ← PrettyPrinter.delab
      (resT.replace λ e ↦ if e.isConstOf full then some (mkConst t) else none)
    `(instance $instName:ident $binders:bracketedBinder* :
        CoeDep $superT (@$(mkIdent (full ++ ctr.name)) $args*) $subT where
        coe := @$(mkIdent (t ++ ctr.name)) $args*)
  elabCommand cmd

def genForT(t composite full: Name) (ctype: Expr) (cs': List TracedConstructor): CommandElabM Unit := do
  -- calculate type indices
  let (ids', ts') ← typeToArgs ctype
  let ids := ids'.map mkIdent
  let ts ← ts'.mapM (λ e ↦ liftTermElabM <| PrettyPrinter.delab e)
  let bbs: TSyntaxArray `Lean.Parser.Term.bracketedBinder ←
      (Array.zip ids ts).mapM (λ (n, t) ↦ `(bracketedBinder| {$n : $t}))

  let cs := cs'.filter (λ c ↦ c.source.toConstantVal.name == t)

  -- coercion function name
  let coe := mkIdent `coe
  let coeFnName := mkIdent (((`coe).append t).append composite)

  let tSub ← liftTermElabM <|
    PrettyPrinter.delab (mkAppN (Expr.fvar (FVarId.mk t)) (ids'.map (Expr.fvar ∘ FVarId.mk)))
  let tSuper ← liftTermElabM <|
    PrettyPrinter.delab (mkAppN (Expr.fvar (FVarId.mk composite)) (ids'.map (Expr.fvar ∘ FVarId.mk)))
  --logInfo m!"tSub: {tSub} - tSuper: {tSuper}"

  -- pattern matching expressions
  let mut pexprs := #[]
  for c in cs do
    --logInfo m!"constructor {c.name}: {c.type}"
    -- constructor parameters
    let (x,y) ← typeToArgs c.type
    let argIds := x.map mkIdent
    let argIds_ts' := Array.zip argIds y

    let lhs ← `($(mkIdent <| c.source.name.append c.name):ident $argIds:term*)
    --logInfo m!"type: {t}"
    --logInfo m!"composite: {composite}"

    --logInfo m!"isRecursiveConstructor: {c.name} {c.source.name} : {c.type}"
    if !isRecursiveConstructor c then
      genCoeDepInst composite full t c

    let argTerms ← argIds_ts'.mapM
      (λ (id, t') ↦ do
          --logInfo m!"names: {t'} {t}"
          if t'.isAppOf full then `(($coeFnName $id))
          -- a reflexive field `x : A₁ → … → T`: `fun y₁ … yₖ => coe (x y₁ … yₖ)`
          else if t'.isForall && t'.getForallBody.isAppOf full then do
            let ys ← (Array.range t'.getForallArity).mapM λ i ↦
              pure (mkIdent (Name.mkSimple s!"y{i}"))
            `(fun $ys* => $coeFnName ($id $ys*))
          else `($id))

    let rhs ← `($(mkIdent <| composite.append c.name):ident $argTerms:term*)
    let p ← `(matchAltExpr| | $lhs => $rhs)
    pexprs := pexprs.push p


  -- match expression
  let param ← mkFreshBinderName
  let m ← `(match $(mkIdent param):ident with $pexprs:matchAlt*)

  -- instance name
  let inst := mkIdent <| ((`SubType).append t).append composite

  -- subtype instance command with ceorcion function

  let indices' ← ((Array.zip ids ts).mapM λ (id, t) ↦ do `(bracketedBinder| {$id:ident : $t}))

  let indices'' := indices'.push (← `(bracketedBinder| ($(mkIdent param):ident : $tSub)))

  let indices:TSyntaxArray `Lean.Parser.Term.bracketedBinder := TSyntaxArray.mk indices''

  let sig ← `(optDeclSig| $indices:bracketedBinder* : $tSuper)
  --logInfo m!"sig: {sig}"

  let coeFn ← `(def $coeFnName:ident $sig := $m)

  let coeCmd ← `(instance $inst: ident $bbs:bracketedBinder* :
                    $(mkIdent `SubType)
                    ($tSub)
                    ($tSuper)
                    where $coe:ident := $coeFnName)

  --logInfo m!"elaborating {coeFn}"
  --logInfo m!"elaborating {coeCmd}"
  -- elaborate instance command
  elabCommand coeFn
  elabCommand coeCmd

/-- Coercions between the sum `full` (written `composite` in generated names) and each of
its constituents. -/
def genCoeInst (composite full: Name) (t: Expr) (cs: List TracedConstructor): CommandElabM Unit := do
  let subtypes :=
    List.filter (not ∘ Name.isPrefixOf `hidden) <|
    List.eraseDups <| cs.map (ConstantVal.name ∘ InductiveVal.toConstantVal ∘ TracedConstructor.source)

  -- type args
  --logInfo m!"t: {t}"

  for s in subtypes do
    genForT s composite full t cs

end LeanToolkit
