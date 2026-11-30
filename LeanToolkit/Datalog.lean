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

  * `relation R(x₁ : T₁, …).` declares the relation `R : T₁ → … → Prop`.  Each fact and
    rule whose head is `R` becomes a constructor of the inductive predicate `R`, named by
    its label: `R` is the *least* relation closed under its rules, with an induction
    principle, as in Datalog.  The free variables of a rule (identifiers that do not
    resolve to anything) become implicit arguments of its constructor.  An argument that
    is the same variable in every head of `R` and every premise on `R` (e.g. `M` in
    `Deduces(M, t)`) is promoted to a parameter by Lean.  Relations that depend on each
    other are declared as mutual inductives.
  * A premise is an atom `R(t₁, …)` or a parenthesised proposition `(p)`, a side
    condition.  Doc comments can be put on relations, facts and rules.
  * `q: R(t₁, …)?` is a query, answered by backward chaining (`solve_by_elim`) over the
    facts and rules of the `datalog` blocks and the lemmas given by `use l₁, … .`; it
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
syntax (name := dlRelation) (docComment)? &"relation" ident "(" dl_field,* ")" "." :
  dl_statement
syntax (name := dlFact) (docComment)? (atomic(ident " : "))? dl_fact : dl_statement
syntax (name := dlRule) (docComment)? (atomic(ident " : "))? dl_rule : dl_statement
syntax (name := dlQuery) (atomic(ident " : "))? dl_query : dl_statement
syntax (name := dlUse) &"use" ident,+ "." : dl_statement

/-- The doc comment of an optional `docComment` node. -/
def optDoc (s : Syntax) : Option (TSyntax ``Lean.Parser.Command.docComment) :=
  if s.getNumArgs == 0 then none else some ⟨s[0]⟩

/-- The label of an optional `ident ":"` node. -/
def optLabel (s : Syntax) : Option Ident :=
  if s.getNumArgs == 0 then none else some ⟨s[0]⟩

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
  fields : Array (Ident × Term)
  doc : Option (TSyntax ``Lean.Parser.Command.docComment)

/-- A fact or rule: its label, doc comment, head and premises. -/
structure Clause where
  label : Option Ident
  doc : Option (TSyntax ``Lean.Parser.Command.docComment)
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

/-- Prove `goal` by backward chaining over the `datalog_rule` lemmas. -/
def runQuery (goal : Term) : TermElabM (Expr × Expr) := do
  let goal ← createMVars goal
  let goalExpr ← elabTerm goal none
  synthesizeSyntheticMVarsNoPostponing
  let lbl := mkIdent `datalog_rule
  let tac ← `(tactic| (intros; solve_by_elim using $lbl:ident))
  let goalMV ← mkFreshExprMVar (some goalExpr)
  let _ ← Tactic.run goalMV.mvarId! (Tactic.evalTactic tac)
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
    let n := c.label.getD (mkIdent (Name.mkSimple s!"clause{i}"))
    match c.doc with
    | some d => `(Lean.Parser.Command.ctor| $d:docComment | $n:ident : $t)
    | none => `(Lean.Parser.Command.ctor| | $n:ident : $t)
  -- (the field names only document the relation)
  let sig ← r.fields.foldrM (fun (_, ty) s => `($ty → $s)) (← `(Prop))
  match r.doc with
  | some d => `(command| $d:docComment inductive $r.name:ident : $sig where $ctors:ctor*)
  | none => `(command| inductive $r.name:ident : $sig where $ctors:ctor*)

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
      let fs ← s.raw[4].getSepArgs.mapM fun f => do
        let `(dl_field| $x:ident : $ty:term) := f | throwErrorAt f "datalog: unexpected field"
        pure (x, ty)
      rels := rels.push { name := ⟨s.raw[2]⟩, fields := fs, doc := optDoc s.raw[0] }
    else if k == ``dlFact then
      let f := s.raw[2]
      clauses := clauses.push ⟨optLabel s.raw[1], optDoc s.raw[0], ⟨f[0]⟩, #[], s⟩
    else if k == ``dlRule then
      let r := s.raw[2]
      clauses := clauses.push
        ⟨optLabel s.raw[1], optDoc s.raw[0], ⟨r[0]⟩, r[2].getSepArgs.map (⟨·⟩), s⟩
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
    for cmd in cmds do
      let opts (o : Options) := (o.setBool `autoImplicit true).setBool `relaxedAutoImplicit true
      withScope (fun sc => { sc with opts := opts sc.opts }) (elabCommand cmd)
    for (r, cs) in rels.zip byRel do
      for (i, c) in cs do
        let n := c.label.getD (mkIdent (Name.mkSimple s!"clause{i}"))
        addRule (← getCurrNamespace) (r.name.getId ++ n.getId) .global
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
