/-
  Datalog.lean

  Datalog embedded in Lean (from LDatalog, https://github.com/qualgebra/LDatalog).

  ```
  datalog {
    /-- The edges of a graph. -/
    relation edge(x : String, y : String).
    relation path(x : String, y : String).

    f1: edge("a", "b").
    f2: edge("b", "c").
    r1: path(x, y) :- edge(x, y).
    r2: path(x, z) :- path(x, y), edge(y, z).

    q0: path("a", "c")?
    q1: path("a", m?)?
  }
  ```

  * `relation R[p₁ : P₁, …](x₁ : T₁, …).` declares the relation
    `R (p₁ : P₁) … : T₁ → … → Prop`; the parameters (any binders: `x : T`, `{α : Type}`, …)
    are optional.  Each fact and rule whose head is `R` becomes a constructor of the
    inductive predicate `R`, named by its label: `R` is the *least* relation closed under
    its rules, with an induction principle, as in Datalog.  An atom on `R` gives the
    explicit parameters first, `R(p₁, …, t₁, …)`, as the parameters themselves.  With
    declared parameters (even `[]`) these are exactly the parameters; otherwise Lean may
    promote an argument that is the same variable everywhere to a parameter.  Relations
    that depend on each other are declared as mutual inductives.
  * The free variables of a clause (identifiers that do not resolve to anything) become
    implicit arguments of its constructor, in order of first occurrence; the label can
    bind them instead, giving their order, types and binder kinds:
    `post {e s e' s'}: Fwd(e', s') :- …`.
  * A premise is an atom `R(t₁, …)` or a parenthesised proposition `(p)`, a side
    condition.  Doc comments can be put on relations, facts and rules.
  * `q: R(t₁, …)?` is a query, answered by backward chaining (`solve_by_elim`, which
    tries the constructors of the goal's relation, whether declared with `datalog` or
    not) over the earlier queries and the lemmas given by `use l₁, … .`; it
    adds the theorem `q`.  Identifiers ending in `?` (`m?`) are unknowns, solved by the
    search: the theorem states the answer.
-/
module

public import Lean
public meta import Lean

public meta section

namespace LeanToolkit.Datalog

open Lean Elab Command Term Meta Parser

/-- The facts, rules and lemmas queries use. -/
register_label_attr datalog_rule

declare_syntax_cat dl_args
syntax "(" term,* ")" : dl_args

declare_syntax_cat dl_atom
syntax ident dl_args : dl_atom
syntax "(" term ")" : dl_atom

declare_syntax_cat dl_fact
syntax dl_atom "." : dl_fact

declare_syntax_cat dl_query
syntax dl_atom "?" : dl_query

declare_syntax_cat dl_rule
syntax dl_atom " :- " dl_atom,+ "." : dl_rule

declare_syntax_cat dl_field
syntax ident " : " term : dl_field

-- `both`: `relation` and `use` are not keywords, but lead their statements
declare_syntax_cat dl_statement (behavior := both)
-- a parameter: `x : T` (explicit), or any binder (`{n : Nat}`, `[DecidableEq α]`)
declare_syntax_cat dl_param
syntax ident " : " term : dl_param
syntax bracketedBinder : dl_param

declare_syntax_cat dl_params
syntax "[" dl_param,* "]" : dl_params

syntax (name := dlRelation) (docComment)? &"relation" ident (dl_params)? "(" dl_field,* ")" "." :
  dl_statement
-- a fact or rule can bind its variables explicitly after its label, to give their order,
-- types and binder kinds: `post {e s e' s'}: …`
syntax (name := dlFact) (docComment)?
  (atomic(ident (ppSpace bracketedBinder)* " : "))? dl_fact : dl_statement
syntax (name := dlRule) (docComment)?
  (atomic(ident (ppSpace bracketedBinder)* " : "))? dl_rule : dl_statement
syntax (name := dlQuery) (atomic(ident " : "))? dl_query : dl_statement
syntax (name := dlUse) &"use" ident,+ "." : dl_statement

/-- The doc comment of an optional `docComment` node. -/
def optDoc (s : Syntax) : Option (TSyntax ``Lean.Parser.Command.docComment) :=
  if s.getNumArgs == 0 then none else some ⟨s[0]⟩

/-- The label of an optional `ident ":"` node. -/
def optLabel (s : Syntax) : Option Ident :=
  if s.getNumArgs == 0 then none else some ⟨s[0]⟩

/-- The binders after the label of an optional `ident bracketedBinder* ":"` node. -/
def optBinders (s : Syntax) : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) :=
  if s.getNumArgs == 0 then #[] else s[1].getArgs.map (⟨·⟩)

/-- An atom as a proposition, and the relation it applies (`none` for a side
condition `(p)`). -/
def parseAtom : TSyntax `dl_atom → CommandElabM (Term × Option Ident)
  | `(dl_atom| ($t:term)) => return (t, none)
  | `(dl_atom| $n:ident ($as:term,*)) => do
    let as := as.getElems
    if as.isEmpty then return (n, some n) else return (← `($n:ident $as*), some n)
  | a => throwErrorAt a "datalog: unexpected atom"

/-- A relation declared in a block. -/
structure Relation where
  name : Ident
  params : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  /-- Whether the parameters were declared (`[…]`): then they are exactly the
  parameters, and Lean does not promote indices. -/
  declared : Bool
  fields : Array (Ident × Term)
  doc : Option (TSyntax ``Lean.Parser.Command.docComment)

/-- A fact or rule: its label, doc comment, head and premises. -/
structure Clause where
  label : Option Ident
  doc : Option (TSyntax ``Lean.Parser.Command.docComment)
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  head : TSyntax `dl_atom
  body : Array (TSyntax `dl_atom)
  ref : Syntax

/-- Add `n` (in the namespace `ns`) to the `datalog_rule` lemmas. -/
def addRule (ns n : Name) (kind : AttributeKind) : CommandElabM Unit := liftCoreM do
  let attr ← ofExcept <| getAttributeImpl (← getEnv) `datalog_rule
  attr.add (ns ++ n) (mkNullNode #[]) kind

/-- Replace the unknowns `x?` of a query by holes. -/
def createMVars (t : Term) : TermElabM Term := do
  let t' ← t.raw.replaceM fun x => do
    if x.isIdent && x.getId.toString.endsWith "?" then return some (← `(_)).raw
    return none
  return ⟨t'⟩

/-- The relations (inductive predicates) whose constructors can prove `e`: its own and,
transitively, those of the premises of their constructors. -/
partial def relationsOf (e : Expr) (acc : NameSet := {}) : MetaM NameSet := do
  let some c := (← whnfR (← instantiateMVars e)).getAppFn.constName? | return acc
  if acc.contains c then return acc
  let some (.inductInfo i) := (← getEnv).find? c | return acc
  unless ← forallTelescopeReducing i.type fun _ b => return b.isProp do return acc
  let mut acc := acc.insert c
  for ctor in i.ctors do
    let t ← inferType (← mkConstWithFreshMVarLevels ctor)
    acc ← forallTelescopeReducing t fun xs _ => xs.foldlM (init := acc) fun acc x => do
      relationsOf (← inferType x) acc
  return acc

/-- Prove `goal` by backward chaining over the constructors of the relations it depends
on and the `datalog_rule` lemmas. -/
def runQuery (goal : Term) : TermElabM (Expr × Expr) := do
  let goal ← createMVars goal
  let goalExpr ← elabTerm goal none
  synthesizeSyntheticMVarsNoPostponing
  let env ← getEnv
  let ctors := (← relationsOf goalExpr).toList.flatMap fun r =>
    match env.find? r with
    | some (.inductInfo i) => i.ctors.map fun c => (⟨mkCIdent c⟩ : Term)
    | _ => []
  let goalMV ← mkFreshExprMVar (some goalExpr)
  let (_, g) ← goalMV.mvarId!.intros
  let (lemmas, ctx) ← SolveByElim.mkAssumptionSet false false ctors [] #[mkIdent `datalog_rule]
  let _ ← g.withContext <| SolveByElim.solveByElim {} lemmas ctx [g]
  let prf ← instantiateMVars goalMV
  let goal ← instantiateMVars goalExpr
  if goal.hasMVar || prf.hasMVar then
    throwError "datalog: the query{indentExpr goal}\nhas unsolved unknowns"
  return (prf, goal)

/-- Answer the query `q`, as the theorem `label`. -/
def elabQuery (label : Option Ident) (q : TSyntax `dl_query) : CommandElabM Unit := do
  let `(dl_query| $a:dl_atom ?) := q | throwErrorAt q "datalog: unexpected query"
  let (goal, _) ← parseAtom a
  let ns ← getCurrNamespace
  let name ← match label with
    | some l => pure (ns ++ l.getId)
    | none => pure (ns ++ (← liftCoreM (mkFreshUserName `datalog_query)))
  liftTermElabM do
    let (prf, type) ← withRef q (runQuery goal)
    let lps := (collectLevelParams {} type).params.toList
    addDecl (.thmDecl { name, levelParams := lps, type, value := prf })
  if let some l := label then
    addDeclarationRangesFromSyntax (ns ++ l.getId) q
  addRule .anonymous name .global

/-- The inductive declaration of a relation, with one constructor per clause. -/
def relationDecl (r : Relation) (cs : Array (Nat × Clause)) :
    CommandElabM (TSyntax `command) := do
  let ctors ← cs.mapM fun (i, c) => do
    let (h, _) ← parseAtom c.head
    let body ← c.body.mapM fun b => return (← parseAtom b).1
    let t ← body.foldrM (fun p q => `($p → $q)) h
    let t ← if c.binders.isEmpty then pure t else `(∀ $c.binders*, $t)
    let n := c.label.getD (mkIdent (Name.mkSimple s!"clause{i}"))
    match c.doc with
    | some d => `(Lean.Parser.Command.ctor| $d:docComment | $n:ident : $t)
    | none => `(Lean.Parser.Command.ctor| | $n:ident : $t)
  -- (the field names only document the relation)
  let sig ← r.fields.foldrM (fun (_, ty) s => `($ty → $s)) (← `(Prop))
  let ps := r.params
  match r.doc with
  | some d => `(command| $d:docComment inductive $r.name:ident $ps* : $sig where $ctors:ctor*)
  | none => `(command| inductive $r.name:ident $ps* : $sig where $ctors:ctor*)

/-- The relations a clause's premises apply. -/
def premiseRelations (c : Clause) : CommandElabM (Array Name) :=
  c.body.filterMapM fun b => return (← parseAtom b).2.map (·.getId)

elab "datalog" "{" ss:dl_statement* "}" : command => do
  -- relations, clauses, and the other statements in order
  let mut rels : Array Relation := #[]
  let mut clauses : Array Clause := #[]
  let mut rest : Array (TSyntax `dl_statement) := #[]
  for s in ss do
    let k := s.raw.getKind
    if k == ``dlRelation then
      let field (f : Syntax) : CommandElabM (Ident × Term) := do
        let `(dl_field| $x:ident : $ty:term) := f | throwErrorAt f "datalog: unexpected field"
        pure (x, ty)
      let param (p : Syntax) : CommandElabM (TSyntax ``Lean.Parser.Term.bracketedBinder) := do
        match p with
        | `(dl_param| $x:ident : $ty:term) => `(Lean.Parser.Term.bracketedBinderF| ($x : $ty))
        | _ => pure ⟨p[0]⟩
      let ps ← if s.raw[3].getNumArgs == 0 then pure #[]
        else s.raw[3][0][1].getSepArgs.mapM param
      let fs ← s.raw[5].getSepArgs.mapM field
      rels := rels.push ⟨⟨s.raw[2]⟩, ps, s.raw[3].getNumArgs != 0, fs, optDoc s.raw[0]⟩
    else if k == ``dlFact then
      let f := s.raw[2]
      clauses := clauses.push
        ⟨optLabel s.raw[1], optDoc s.raw[0], optBinders s.raw[1], ⟨f[0]⟩, #[], s⟩
    else if k == ``dlRule then
      let r := s.raw[2]
      clauses := clauses.push
        ⟨optLabel s.raw[1], optDoc s.raw[0], optBinders s.raw[1], ⟨r[0]⟩,
          r[2].getSepArgs.map (⟨·⟩), s⟩
    else rest := rest.push s
  -- each clause belongs to the relation of its head
  let relNames := rels.map (·.name.getId)
  let mut byRel : Array (Array (Nat × Clause)) := rels.map fun _ => #[]
  for h : i in [:clauses.size] do
    let c := clauses[i]
    let some n := (← parseAtom c.head).2
      | throwErrorAt c.head "datalog: the head of a clause must be an atom `R(…)`"
    let some j := relNames.idxOf? n.getId
      | throwErrorAt n "datalog: {n} is not declared in this block (`relation {n}(…).`)"
    byRel := byRel.modify j (·.push (i + 1, c))
  -- declare the relations: one by one if none depends on a later one, else mutually
  if !rels.isEmpty then
    let decls ← (rels.zip byRel).mapM fun (r, cs) => relationDecl r cs
    let mut forward := false
    for h : j in [:rels.size] do
      for (_, c) in byRel[j]! do
        for n in ← premiseRelations c do
          if let some k := relNames.idxOf? n then
            if k > j then forward := true
    let cmds : Array Command :=
      if forward then
        #[⟨mkNode ``Lean.Parser.Command.mutual
          #[mkAtom "mutual", mkNullNode (decls.map (·.raw)), mkAtom "end"]⟩]
      else decls
    let promote := !rels.any (·.declared)
    for cmd in cmds do
      let opts (o : Options) := ((o.setBool `autoImplicit true).setBool `relaxedAutoImplicit
        true).setBool `inductive.autoPromoteIndices promote
      withScope (fun sc => { sc with opts := opts sc.opts }) (elabCommand cmd)
  -- then the `use` statements and queries, in order
  for s in rest do
    let k := s.raw.getKind
    if k == ``dlUse then
      for i in s.raw[1].getSepArgs do
        let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
        addRule .anonymous n .local
    else if k == ``dlQuery then
      elabQuery (optLabel s.raw[0]) ⟨s.raw[1]⟩
    else throwErrorAt s "datalog: unexpected statement"

end LeanToolkit.Datalog
