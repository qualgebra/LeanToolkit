import LeanToolkit

/-
  Sums of parameterized types, inside namespaces, with functions whose discriminant is
  not their first argument (an LTL-like logic split into a propositional and a
  temporal part).
-/
namespace test.params

namespace Prop'

inductive Formula (P : Type) : Type
  /-- An atomic proposition. -/
  | atom (p : P)
  | not (φ : Formula P)
  | or (φ ψ : Formula P)

variable {P : Type}

def size : Formula P → Nat
  | .atom _ => 1
  | .not φ => size φ + 1
  | .or φ ψ => size φ + size ψ + 1

/-- Satisfaction at position `i` of a sequence of valuations. -/
def Sat (σ : Nat → P → Prop) : Nat → Formula P → Prop
  | i, .atom p => σ i p
  | i, .not φ => ¬ Sat σ i φ
  | i, .or φ ψ => Sat σ i φ ∨ Sat σ i ψ

end Prop'

namespace Temp

inductive Formula (P : Type) : Type
  /-- Next. -/
  | next (φ : Formula P)
  /-- Until. -/
  | «until» (φ ψ : Formula P)

variable {P : Type}

def size : Formula P → Nat
  | .next φ => size φ + 1
  | .until φ ψ => size φ + size ψ + 1

def Sat (σ : Nat → P → Prop) : Nat → Formula P → Prop
  | i, .next φ => Sat σ (i + 1) φ
  | i, .until φ ψ => ∃ k, i ≤ k ∧ Sat σ k ψ ∧ ∀ j, i ≤ j → j < k → Sat σ j φ

end Temp

namespace LTL

/-- LTL formulas. -/
inductive Formula := Prop'.Formula |+ Temp.Formula
  deriving DecidableEq

/--
info: inductive test.params.LTL.Formula : Type → Type
number of parameters: 1
constructors:
test.params.LTL.Formula.atom : {P : Type} → P → Formula P
test.params.LTL.Formula.not : {P : Type} → Formula P → Formula P
test.params.LTL.Formula.or : {P : Type} → Formula P → Formula P → Formula P
test.params.LTL.Formula.next : {P : Type} → Formula P → Formula P
test.params.LTL.Formula.until : {P : Type} → Formula P → Formula P → Formula P
-/
#guard_msgs in
#print Formula

-- modifiers, constructor doc comments and `deriving` are kept
open Lean Elab Command in
/-- info: [some "LTL formulas. ", some "An atomic proposition. ", some "Until. "] -/
#guard_msgs in
#eval show CommandElabM Unit from do
  let docs ← [``Formula, ``Formula.atom, ``Formula.until].mapM λ n ↦ do findDocString? (← getEnv) n
  logInfo m!"{repr docs}"
example : DecidableEq (Formula Nat) := inferInstance

-- coercions from the constituents, and back from their constructors
example : Formula Nat := (Prop'.Formula.atom 3 : Prop'.Formula Nat)
example : Prop'.Formula Nat := (Formula.atom 3 : Formula Nat)

variable {P : Type}

/-- The size of a formula. -/
fnsum size {P : Type} : Formula P → Nat := Prop'.size |+ Temp.size

example : size (.next (.or (.atom 1) (.not (.atom 2))) : Formula Nat) = 5 := rfl

-- the discriminant is the third argument
fnsum Sat {P : Type} (σ : Nat → P → Prop) : Nat → Formula P → Prop := Prop'.Sat |+ Temp.Sat

example (σ : Nat → P → Prop) (i : Nat) (p : P) : Sat σ i (.atom p) ↔ σ i p := Iff.rfl
example (σ : Nat → P → Prop) (i : Nat) (φ : Formula P) :
    Sat σ i (.next φ) ↔ Sat σ (i + 1) φ := Iff.rfl
example (σ : Nat → P → Prop) (i : Nat) (φ ψ : Formula P) :
    Sat σ i (.until φ ψ) ↔ ∃ k, i ≤ k ∧ Sat σ k ψ ∧ ∀ j, i ≤ j → j < k → Sat σ j φ := Iff.rfl
example (σ : Nat → P → Prop) (i : Nat) (φ : Formula P) :
    Sat σ i (.not φ) ↔ ¬ Sat σ i φ := by simp [Sat]

-- cases given by hand (here, most of them) can use the named arguments
fnsum Sat' {P : Type} (σ : Nat → P → Prop) (i : Nat) (φ : Formula P) : Prop :=
    Prop'.Sat |+ Temp.Sat
  | .not φ => ¬ Sat' σ i φ
  | .or φ ψ => Sat' σ i φ ∨ Sat' σ i ψ
  | .next φ => Sat' σ (i + 1) φ
  | .until φ ψ => ∃ k, i ≤ k ∧ Sat' σ k ψ ∧ ∀ j, i ≤ j → j < k → Sat' σ j φ

example (σ : Nat → P → Prop) : ∀ i (φ : Formula P), Sat' σ i φ ↔ Sat σ i φ := by
  intro i φ
  induction φ generalizing i <;> simp_all [Sat, Sat']

end LTL

end test.params

namespace test.params.LTL
-- the generated cases are the constituents' own cases, inlined
example (σ : Nat → P → Prop) (i : Nat) (p : P) : Sat σ i (.atom p) = σ i p := by simp [Sat]
example (p : Nat) : size (.atom p : Formula Nat) = 1 := by simp [size]

-- a case given by hand replaces the generated one
fnsum size' {P : Type} : Formula P → Nat := Prop'.size |+ Temp.size
  | .next φ => size' φ + 10

example : size' (.next (.atom 1) : Formula Nat) = 11 := rfl
example : size' (.not (.atom 1) : Formula Nat) = 2 := rfl

-- a nested pattern (an interaction of the two components) only covers part of the
-- `next` case: the generated `next` case, after it, covers the rest
fnsum size'' {P : Type} : Formula P → Nat := Prop'.size |+ Temp.size
  | .next (.atom _) => 0

example : size'' (.next (.atom 1) : Formula Nat) = 0 := rfl
example : size'' (.next (.next (.atom 1)) : Formula Nat) = 1 := rfl
example : size'' (.until (.next (.atom 1)) (.atom 2) : Formula Nat) = 2 := rfl

-- an alternative matching anything covers all the remaining cases
fnsum depth₀ {P : Type} : Formula P → Nat := Prop'.size |+ Temp.size
  | .atom _ => 0
  | _ => 1

example : depth₀ (.atom 1 : Formula Nat) = 0 := rfl
example : depth₀ (.next (.atom 1) : Formula Nat) = 1 := rfl

-- the recursive cases of a theorem cannot be generated
theorem Prop'.size_pos : ∀ φ : Prop'.Formula P, 0 < Prop'.size φ := by
  intro φ; cases φ <;> simp [Prop'.size]
theorem Temp.size_pos : ∀ φ : Temp.Formula P, 0 < Temp.size φ := by
  intro φ; cases φ <;> simp [Temp.size]

/--
error: fnsum: test.params.LTL.Prop'.size_pos has no unfolding equation (is it a theorem?); give the not case explicitly
-/
#guard_msgs in
fnsum size_pos {P : Type} (φ : Formula P) : 0 < size φ := Prop'.size_pos |+ Temp.size_pos

fnsum size_pos' {P : Type} (φ : Formula P) : 0 < size φ := Prop'.size_pos |+ Temp.size_pos
  | .not _ | .or _ _ | .next _ | .until _ _ => by simp [size]

example : 0 < size (.atom 1 : Formula Nat) := size_pos' _
end test.params.LTL
