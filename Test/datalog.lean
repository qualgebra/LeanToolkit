import LeanToolkit.Datalog

/-
  Tests for the `datalog` command.
-/

namespace test.datalog

/-! ### Parameters, side conditions and doc comments -/

datalog {

/-- The numbers derivable from the axioms `M` by counting up. -/
relation Derivable(M : List Nat, n : Nat).

/-- An axiom is derivable. -/
ax: Derivable(M, n) :- (n ∈ M).
succ: Derivable(M, n + 1) :- Derivable(M, n).

use List.mem_cons_self.
q: Derivable([3], 5)?
}

-- `M` is the same variable everywhere: Lean promotes it to a parameter
/--
info: inductive test.datalog.Derivable : List Nat → Nat → Prop
number of parameters: 1
constructors:
test.datalog.Derivable.ax : ∀ {M : List Nat} {n : Nat}, n ∈ M → Derivable M n
test.datalog.Derivable.succ : ∀ {M : List Nat} {n : Nat}, Derivable M n → Derivable M (n + 1)
-/
#guard_msgs in
#print Derivable

/--
info: theorem test.datalog.q : Derivable [3] 5 :=
Derivable.succ (Derivable.succ (Derivable.ax List.mem_cons_self))
-/
#guard_msgs in
#print q

-- facts and rules are constructors, not axioms
/-- info: 'test.datalog.q' does not depend on any axioms -/
#guard_msgs in
#print axioms q

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  unless (← findDocString? env ``Derivable).isSome && (← findDocString? env ``Derivable.ax).isSome do
    throwError "doc comments are lost"

-- the least relation: induction
theorem derivable_ge {M : List Nat} {n : Nat} (h : Derivable M n) : ∃ m ∈ M, m ≤ n := by
  induction h with
  | ax h => exact ⟨_, h, Nat.le_refl _⟩
  | succ _ ih => obtain ⟨m, hm, hle⟩ := ih; exact ⟨m, hm, Nat.le_succ_of_le hle⟩

/-! ### Declared parameters -/

datalog {

/-- Reachability in the graph `E`. -/
relation Reach[E : Nat → Nat → Prop](x : Nat, y : Nat).

here: Reach(E, x, x).
step: Reach(E, x, z) :- (E x y), Reach(E, y, z).
}

-- `E` is a parameter, although `here` binds no other variable before it
/--
info: inductive test.datalog.Reach : (Nat → Nat → Prop) → Nat → Nat → Prop
number of parameters: 1
constructors:
test.datalog.Reach.here : ∀ {E : Nat → Nat → Prop} {x : Nat}, Reach E x x
test.datalog.Reach.step : ∀ {E : Nat → Nat → Prop} {x y z : Nat}, E x y → Reach E y z → Reach E x z
-/
#guard_msgs in
#print Reach

-- queries use the constructors of relations declared without `datalog` too
inductive Succ : Nat → Nat → Prop
  | mk {n} : Succ n (n + 1)

datalog {
qr: Reach(Succ, 1, 3)?
}

-- an implicit parameter: atoms give only the explicit arguments
datalog {

relation Mem[{α : Type}](a : α, l : List α).

head: Mem(a, a :: l).
tail: Mem(a, b :: l) :- Mem(a, l).

qm: Mem(2, [1, 2, 3])?
}

/--
info: inductive test.datalog.Mem : {α : Type} → α → List α → Prop
number of parameters: 1
constructors:
test.datalog.Mem.head : ∀ {α : Type} {a : α} {l : List α}, Mem a (a :: l)
test.datalog.Mem.tail : ∀ {α : Type} {a : α} {l : List α} {b : α}, Mem a l → Mem a (b :: l)
-/
#guard_msgs in
#print Mem

/-! ### Clause binders: order, types and explicit arguments -/

datalog {

-- `[]`: no parameters (otherwise Lean would promote `m`, the same everywhere)
relation Le[](m : Nat, n : Nat).

-- without binders, the variables are implicit, in order of first occurrence (`n m`)
step: Le(m, n + 1) :- Le(m, n).
-- with binders: explicit `n`, and the order and types given
refl (n : Nat): Le(n, n).
}

/--
info: inductive test.datalog.Le : Nat → Nat → Prop
number of parameters: 0
constructors:
test.datalog.Le.step : ∀ {m n : Nat}, Le m n → Le m (n + 1)
test.datalog.Le.refl : ∀ (n : Nat), Le n n
-/
#guard_msgs in
#print Le

datalog {

relation Sub(s : List Nat, t : List Nat).

-- `x` gets its type from the binder, not from `insert`
cons {x : Nat} {s t}: Sub(x :: s, x :: t) :- Sub(s, t).
nil: Sub([], []).
}

/-- info: @Sub.cons : ∀ {x : Nat} {s t : List Nat}, Sub s t → Sub (x :: s) (x :: t) -/
#guard_msgs in
#check @Sub.cons

/-! ### Mutually recursive relations -/

datalog {

relation Even(n : Nat).
relation Odd(n : Nat).

zero: Even(0).
evenSucc: Even(n + 1) :- Odd(n).
oddSucc: Odd(n + 1) :- Even(n).

q4: Even(4)?
}

/--
info: theorem test.datalog.q4 : Even 4 :=
Even.evenSucc (Odd.oddSucc (Even.evenSucc (Odd.oddSucc Even.zero)))
-/
#guard_msgs in
#print q4

theorem not_odd_zero : ¬ Odd 0 := nofun

/-! ### Unknowns -/

datalog {

relation Edge(x : Nat, y : Nat).
e1: Edge(1, 2).
e2: Edge(2, 3).

qn: Edge(2, n?)?
}

/-- info: test.datalog.qn : Edge 2 3 -/
#guard_msgs in
#check qn

/-! ### Errors -/

/-- error: datalog: Undeclared is not declared in this block (`relation Undeclared(…).`) -/
#guard_msgs in
datalog {
relation Known(n : Nat).
f: Undeclared(1).
}

/-! ### Reachability (LDatalog's example1) -/

namespace reach

datalog {

/-- The edges of a graph. -/
relation edge(x : String, y : String).
/-- Paths in the graph: the transitive closure of `edge`. -/
relation path(x : String, y : String).

r1: path(x, y) :- edge(x, y).
r2: path(x, z) :- path(x, y), edge(y, z).
f1: edge("a", "b").
f2: edge("b", "c").
f3: edge("b", "d").

q0: path("a", "c")?
q1: path("b", m?)?
-- failing q2: path("c", "d")?
}

-- the relations are inductive predicates, with one constructor per fact or rule
/--
info: inductive test.datalog.reach.path : String → String → Prop
number of parameters: 1
constructors:
test.datalog.reach.path.r1 : ∀ {x y : String}, edge x y → path x y
test.datalog.reach.path.r2 : ∀ {x y z : String}, path x y → edge y z → path x z
-/
#guard_msgs in
#print path

/--
info: theorem test.datalog.reach.q0 : path "a" "c" :=
path.r2 (path.r1 edge.f1) edge.f2
-/
#guard_msgs in
#print q0

/--
info: theorem test.datalog.reach.q1 : path "b" "c" :=
path.r1 edge.f2
-/
#guard_msgs in
#print q1

-- the least relation: `path "c" "d"` does not hold, by induction
theorem not_path_c : ∀ y, ¬ path "c" y := by
  intro y h
  generalize hx : "c" = x at h
  induction h with
  | r1 e => cases e <;> simp_all
  | r2 _ e ih => cases e <;> simp_all

end reach

end test.datalog
