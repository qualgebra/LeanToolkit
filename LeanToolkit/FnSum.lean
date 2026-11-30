--
--  FnSum.lean
--
import LeanToolkit.Common
import LeanToolkit.Subtype
import LeanToolkit.Coe

open Lean Lean.Meta
open Elab
open Command
open Lean.Elab.Term
--open Lean.Parser.Term
open Lean.Parser.Command

--open Lean Elab Command Lean.Meta Lean.Elab.Term
--open Lean.Parser.Term
--open Lean.Parser.Command
--open Meta
--open Std

-- namespace AR.Tools.Compose.FnSum

set_option pp.fieldNotation false

structure Fn where
  name: Name
  type: Expr
  body: Expr
  alts: Array (TSyntax `term × TSyntax `term)

def adjustType (env: Environment) (t: Expr) (subs: List (Name × Name)): Expr :=
  t.replace λ e ↦
        match e.constName? with
        | some n' => adjustSubTypeName env n' subs >>= some
        | none => none

def extractAlts (n:Name) (e: Expr) (subs: List (Name × Name)): TermElabM (Array Syntax) := do
  let env ← getEnv
  let s := (e.find? λ e ↦
    let e' := e.eq?
    match e' with
    | some (l, t, r) => t.isAppOf n
    | _ => false)
  --logInfo m!"e: {e} - n: {n}"
  --logInfo m!"s: {s}"

  let e' := if s.isSome then s.get! else e
  let e' := e'.replace λ e ↦
    let c := e.const?
    match c with
    | some (c', _) =>
        let v? := env.find? c'
        match v? with
        | some (ConstantInfo.ctorInfo v) =>
            some (mkConst (v.induct.append v.name) [])
        | _ => none
    | _ => none
  --logInfo m!"e': {e'}"
  let stx:Syntax ← PrettyPrinter.delab e'
  --logInfo m!"expression: {e'}"
  --logInfo m!"expression raw: {e'.dbgToString}"
  --logInfo m!"term: {stx}"
  let m := stx.find? (λ s ↦ s.isOfKind `Lean.Parser.Term.matchAlts)

  match m with
  | some m' =>
      let m' ← m'.replaceM λ stx ↦
        let o := adjustSubTypeName env stx.getId subs
        match o with
        | some (Expr.const x _) => do
            let r ← `($(mkIdent x))
            return (some r)
        | _ => pure none
      let x := m'.getNumArgs
      let y := m'[0].getNumArgs
      --logInfo m!"arg count: {x} {y}"
      return m'[0].getArgs
  | none => return #[]


/-

-/

-- def composeFns (subs: List (Name × Name)): List Fn → TermElabM Fn
-- | [] => throwError "Empty list of functions."
-- | x :: [] => do
--     let env ← getEnv
--     let t := adjustType env x.type subs
--     logInfo m!"alts: {x.alts}"
--     pure (Fn.mk x.name t x.body x.alts)
-- | x :: xs => do
--     let env ← getEnv
--     let r ← composeFns subs xs
--     let t := adjustType env x.type subs
--     logInfo m!"comparing types {t} - {r.type}"
--     if (← isDefEq t r.type) then
--       logInfo m!"composing alts of dims {x.alts.size} and {r.alts.size}"
--       let sum := x.alts ++ r.alts
--       logInfo m!"sum: {sum}"
--       return (Fn.mk x.name t x.body sum)
--     else
--       throwError m!"Failed to sum up different types: {t} - {r.type}"


--end AR.Tools.Compose.FnSum

-- syntactic category for summing functions
declare_syntax_cat functions

abbrev altT := Lean.Parser.Term.matchAlt

syntax (name := singletonFn) ident: functions
syntax (name := funSum) functions " |+ " functions : functions
--syntax (name := expAlts) functions : functions

private partial
def getFnVals': TSyntax `functions → TermElabM (List Name)
| `(functions| $i:ident) => return [i.getId]
| `(functions| $l:functions |+ $r:functions) => do
      let x ← getFnVals' l
      let y ← getFnVals' r
       return x ++ y
| _ => return  []

/-
  normalizes a syntactic pattern by replacing dot-notation application
  (e.g., x.foo) into a plain application (foo x).
-/

partial def normalizePattern (tname: Name) (f: Syntax): Syntax :=
  let normalizeHead (s: Syntax) :=
    let id := s.getId
    mkIdent <| if id.components.length == 1 then tname.append id else id
  if f.isOfKind `Lean.Parser.Term.app then
    let t := f.getArg 0
    let args := (f.getArg 1).asNode.getArgs
    if t.isOfKind `Lean.Parser.Term.proj then
      --mkNode `Lean.Parser.Term.app
      Syntax.mkApp
        (normalizeHead (t.getArg 2))
        (TSyntaxArray.mk <| #[t.getArg 0] ++ args)
    else Syntax.mkApp
      (normalizeHead t)
      (args.map (TSyntax.mk ∘ (normalizePattern tname)))
  else if f.isOfKind `Lean.Parser.Term.proj then
    let a: TSyntax `term := TSyntax.mk <| f.getArg 0
    --let id' := f.getArg 2 |> Syntax.getId
    let id := normalizeHead (f.getArg 2)
    let b: TSyntax `term := Syntax.mkApp id #[]
    Syntax.mkApp b #[a]
  else
    f.modifyArgs λ as ↦ (as.map (normalizePattern tname))

def getFnVals (tname lhs: Name) (stx: TSyntax `functions) (subs: List (Name × Name)): CommandElabM (List Fn × Expr) := do
  let fs' ← liftTermElabM <| getFnVals' stx
  let fs := List.eraseDups fs'
  --logInfo m!"functions: {fs}"
  let env ← getEnv

  fs.forM λ f ↦
    addFnPair f lhs

  let mut fnType: Option Expr := none
  let mut ret: List Fn := []

  for f' in fs do
    let o' ← liftTermElabM <| Lean.Meta.getUnfoldEqnFor? f'
    let o := match o' with
             | some x => x
             | _ => f'

    let alts' ← liftTermElabM <| extractAlts f' ((← getConstInfo o).value!) subs
    let alts ← alts'.mapM λ x ↦ do
      let p' := ((x.getArg 1).getArg 0).getArg 0
      let p := normalizePattern tname p'
      --logInfo m!"normalizing {p'} into {p}"
      let a: TSyntax `term := TSyntax.mk p
      let b: TSyntax `term := TSyntax.mk (x.getArg 3)
      return (a,b)

    --logInfo m!"found alts: {alts}"
    let t := /-adjustType-/ (← getConstInfo f').type --subs

    if h: fnType.isSome then
      let t₁ := adjustType env t subs
      let t₂ := adjustType env (fnType.get h) subs
      let e ← liftTermElabM <| Meta.isDefEq t₁ t₂
      if !e then throwError "Incompatible function types {t₁} and {t₂}."
    else
      fnType := some t

    ret := (Fn.mk f' t ((← getConstInfo f').value!) alts) :: ret

  return (ret.reverse, fnType.get!)

open Parser.Term

def findSubFunction(fns: List Fn) (source: Name): MetaM (Option Fn) := do
  if h: fns.length = 1 then pure (fns[0]) else
  fns.findM? λ f ↦ do
    if h: f.type.isForall then
      let firstArg := f.type.forallDomain h
      let n := Lean.mkConst source []
      --logInfo m!"matching {firstArg} with {n}"
      Meta.isDefEq n firstArg
    else pure false

def paramCount: Expr → Nat
| .forallE _ _ e _ => 1 + paramCount e
| _ => 0

def abstractConstructor(c: TracedConstructor): MetaM (TSyntax `term × TSyntaxArray `ident) := do
  let n := if c.type.isSome then paramCount c.type.get! else 0
  let mut ps: List (TSyntax `term) := []
  for _ in List.range n do
    ps := mkIdent (← mkFreshBinderName) :: ps
  let x ← `(.$(mkIdent c.name) $(ps.toArray):term*)
  let y: TSyntaxArray `ident :=  TSyntaxArray.mk ps.toArray
  return (x, y)

-- def unpack (stx: TSyntax `term): TSyntax `term :=
--   stx.raw.modifyArgs
--     λ args ↦ args.map
--       λ a ↦ let cs := a.getId.componentsRev
--             cs.tail.foldr
--               λ c cs ↦ `(term| $(mkIdent c) $cs*)
--            `(term| $cs.head)
partial def getSyntaxHead (s: Syntax): Syntax :=
  if s.hasArgs then getSyntaxHead (s.getArg 0) else s

def findRhs (fn: Fn) (ctor: Name): TermElabM (TSyntax `term × TSyntax `term) := do
  let some r ← fn.alts.findM? λ a ↦ do
    let p := a.1.raw
    --let p ← normalizeTerm p'
    --logInfo m!"pattern: {p} - {p.getArgs.map Syntax.getKind}"
    let h := getSyntaxHead p
    let x := h.find? λ y ↦ ctor.isSuffixOf y.getId
    --logInfo m!"matching {ctor} against {p} - {h} - {x}"
    return x.isSome --(x.getId == ctor)
    | throwError "constructor {ctor} not found in {fn.name}"
  return r

def generateAltFor (fns: List Fn) (c: TracedConstructor): TermElabM (TSyntax `Lean.Parser.Term.matchAlt) := do
  let some f ← findSubFunction fns c.source.name | throwError "Function with matching source not found."
  --logInfo m!"sub-function: {f.name}"
  let (lh, rh) ← findRhs f c.name
  --logInfo m!"\t matched {c.name} with {lh} => {rh}"
  `(matchAltExpr| | $lh => $rh)

def generateMatchAlts (s: SuperType) (fns: List Fn) (ps: TSyntaxArray `ident): TermElabM (TSyntaxArray `Lean.Parser.Term.matchAlt) := do
  let cs := /-if rec then s.cs else-/ s.cs.filter (not ∘ isRecursiveConstructor)
  let alts ← cs.mapM λ c ↦ do
    --logInfo m!"constructor: {c.name} - {s.type}"
    --let cnsTerm := mkIdent c.name
    let some f ← findSubFunction fns c.source.name | throwError "Function with matching source not found."
    let (lhs,_) ← abstractConstructor c
    --let mut rhs: TSyntax `term ← `(none)
    let rhs ← `($(mkIdent f.name) $ps* ($lhs))
    `(matchAltExpr| | $lhs => $rhs)

  pure <| TSyntaxArray.mk alts.toArray

def checkTypeCompat: Expr → Expr → TermElabM Bool
| .forallE _ t₁ _ _, .forallE _ t₂ _ _ => do return (← Meta.isDefEq t₁ t₂) || (← checkTypeCompat t₁ t₂)
| t₁, t₂ => t₁.isSubtypeOf t₂

def extractMissingAlts (msg: String): List Name :=
  (msg.split (. == '\n')).toList
      |> (List.filter (String.Slice.startsWith . '('))
      |> (List.map λ s ↦ (String.Slice.split s Char.isWhitespace).toList.head!)
      |> (List.map λ s ↦ (s.drop 1).toString)
      |> List.map String.toName

def findCtor (t: SuperType) (n: Name): CommandElabM TracedConstructor := do
  --logInfo m!"constructors: {t.cs.map TracedConstructor.name}"
  let some c := t.cs.find? λ x ↦ x.name == n.componentsRev.head! | throwError "Can't find constructor {n}"
  --logInfo m!"matching {n} with {c.name}"
  return c

def isMissingCaseMsg (m: Message): CommandElabM Bool := do
  let s ← m.toString
  return s.contains "Missing cases"

def isSomeOtherError (m: Message): CommandElabM Bool := do
  let s ← m.toString
  return s.contains "error" && !(← isMissingCaseMsg m)

def runSumCommand'
  (d:TSyntax `ident)
  (sig:TSyntax `term)
  (ps: Array Ident)
  (v: Ident)
  (alts: TSyntaxArray `Lean.Parser.Term.matchAlt)
: CommandElabM Unit := do
  let body ← `(fun $ps* => match $v:ident with $alts:matchAlt*)
  let cmd ← `(def $d : $sig := $body)
  elabCommand cmd

def runSumCommand
  (d:TSyntax `ident)
  (sig:TSyntax `term)
  (ps: Array Ident)
  (v: Ident)
  (alts: TSyntaxArray `Lean.Parser.Term.matchAlt)
: CommandElabM (Array Message) := do
  let cmdState ← get
  modify λ s ↦ {s with messages := {} }

  try
    runSumCommand' d sig ps v alts
    let newMessages' := (← get).messages.toArray
    --newMessages'.forM λ m ↦ do
    --  let s ← liftIO <| m.toString
    --  logInfo m!"msg: {s}"
    pure newMessages'
  catch e =>
    logInfo m!"error: {e.toMessageData}"
    throw e
  finally
    modify λ _ ↦ cmdState

partial def runAndProcessSumCommand
  (s: SuperType)
  (fns: List Fn)
  (d:TSyntax `ident)
  (sig:TSyntax `term)
  (ps: Array Ident)
  (v: Ident)
  (alts: TSyntaxArray `Lean.Parser.Term.matchAlt)
: CommandElabM Unit := do
  let r ← runSumCommand d sig ps v alts
  --let _ ← r.mapM λ m ↦ do
    --let s ← liftIO <| m.toString
    --logInfo m!"resulting message: {s}"

  let e ← r.findM? isSomeOtherError
  match e with
  | some e' => logInfo m!"{← e'.toString}"
  | none =>
    let newMessages ← r.filterM isMissingCaseMsg
    --if newMessages.size <= 1 then
      --logInfo m!"elaborated: {cmd}"
    let r ←
      if h: newMessages.size > 0 then
        let m ← newMessages[0].toString
        (extractMissingAlts m).mapM (findCtor s)
      else pure []
    -- try to syntactically generate theh missing cases
    -- one-by-one, excluding the ones that fail.
    let as ← liftTermElabM <| r.mapM (generateAltFor fns)
    let as' ← as.mapM λ a ↦ do
      try
        let _ ← runSumCommand d sig ps v (alts ++ [a])
        return some a
      catch e => return none
    runSumCommand' d sig ps v (alts ++ (as'.filterMap id).toArray)

def elabFn (d:TSyntax `ident) (sig':TSyntax `Lean.Parser.Command.optDeclSig) (fs':TSyntax `functions) (as:TSyntaxArray `altT) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  withNamespace ns do
  let lhs := d.getId

  -- subtypes
  let subs ← liftTermElabM <| findSubTypes
  --logInfo m!"subs: {subs}"
  let (params', some ret') := expandOptDeclSig sig' | throwError "Function return type missing."
  let params: TSyntaxArray `Lean.Parser.Term.bracketedBinder := TSyntaxArray.mk params'.getArgs
  let ret: TSyntax `term := TSyntax.mk ret'
  let sig ←
    if params.size > 0 then
      `(∀ $params:bracketedBinder* , $ret)
    else `($ret)

  let expectedType ← liftTermElabM <| elabType sig
  let (_, argTypes) ← typeToArgs expectedType
  let some idx ← liftTermElabM <| argTypes.findIdxM? (isInductive ∘ Expr.constName!) | throwError "No inductive parameters."
  let t := argTypes[idx]!
  let some s ← liftTermElabM <| findSuperType t | throwError "Type {t} is not a super-type."
  let (fs, t') ← getFnVals s.name lhs fs' subs.toList
  if argTypes.isEmpty then
    throwError m!"Bogus function type {t'}"

  if h: fs.length == 1 then
    have h': fs ≠ [] := by grind
    let b ← liftTermElabM <| PrettyPrinter.delab (fs.head h').body
    let cmd ← `(def $d : $sig := $b)
    elabCommand cmd
  else
    let leadingParams ← (Array.range idx).mapM (λ _ ↦ liftTermElabM <| mkFreshIdent sig)
    let v ← liftTermElabM <| mkFreshIdent sig
    let ps := leadingParams.append #[v]

    --let alts ←
      --if fs.length = 1 then
      --   let some h := fs.head? | throwError "Summands should never be empty."
      --   liftTermElabM <| PrettyPrinter.delab h.body
      --else
        --logInfo m!"t: {t}"

    let leadingParams ← (Array.range idx).mapM (λ _ ↦ liftTermElabM <| mkFreshIdent sig)
    let alts': TSyntaxArray `Lean.Parser.Term.matchAlt ← liftTermElabM <| generateMatchAlts s fs leadingParams
        --logInfo m!"alts: {alts}"

        --let xs :=
    let alts := TSyntaxArray.mk as.raw ++ alts'

        --`(fun $ps* => match $v:ident with $xs:matchAlt*)

    let _ ← runAndProcessSumCommand s fs d sig ps v alts

 elab "fn " d:ident sig:optDeclSig " := " fs:functions as:altT* : command => elabFn d sig fs as
--elab "fnRec " d:ident sig:optDeclSig " := " fs:functions as:altT* : command => elabFn true d sig fs as
