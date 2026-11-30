import LeanToolkit

/-
  A constituent with a reflexive field (a function into the type itself), as in
  extended temporal logic: `aut A (args : Fin n → Formula P)` applies an automaton to
  `n` argument formulas.
-/

namespace test.reflexive

namespace Prop'
inductive Formula (P : Type) : Type
  | atom (p : P)
  | not (φ : Formula P)
def size {P : Type} : Formula P → Nat
  | .atom _ => 0
  | .not φ => size φ + 1
def Sat {P : Type} (σ : Nat → P → Prop) : Nat → Formula P → Prop
  | i, .atom p => σ i p
  | i, .not φ => ¬ Sat σ i φ
end Prop'

namespace Aut
inductive Formula (P : Type) : Type
  /-- The words of `A` over `n` letters, letter `j` standing for `args j`. -/
  | aut {n : Nat} (A : List (List (Fin n))) (args : Fin n → Formula P)
/-- A word matches from position `i` when each letter's formula holds at its position. -/
def Sat {P : Type} (σ : Nat → P → Prop) : Nat → Formula P → Prop
  | i, .aut A args => ∃ w ∈ A, ∀ (j : Nat) (hj : j < w.length), Sat σ (i + j) (args w[j])
end Aut

inductive ETL := Prop'.Formula |+ Aut.Formula

-- the coercion maps the reflexive field pointwise
example (A : List (List (Fin 2))) (args : Fin 2 → Aut.Formula Nat) :
    ((Aut.Formula.aut A args : Aut.Formula Nat) : ETL Nat) =
      .aut A (fun j => (args j : ETL Nat)) := rfl

fnsum Sat {P : Type} (σ : Nat → P → Prop) : Nat → ETL P → Prop := Prop'.Sat |+ Aut.Sat

example (σ : Nat → Nat → Prop) (i : Nat) (A : List (List (Fin 2))) (args : Fin 2 → ETL Nat) :
    Sat σ i (.aut A args) ↔ ∃ w ∈ A, ∀ (j : Nat) (hj : j < w.length), Sat σ (i + j) (args w[j]) :=
  Iff.rfl

/-- `p` at positions `0` and `1`: the word `[0, 0]` over the letter `p`. -/
def pp : ETL Nat := .aut [[0, 0]] (fun _ : Fin 1 => .atom 0)

example : Sat (fun i p => p = 0 ∧ i < 2) 0 pp := ⟨[0, 0], by simp, fun j hj => ⟨rfl, by simp at hj; omega⟩⟩
example : ¬ Sat (fun i p => p = 0 ∧ i < 1) 0 pp := fun ⟨w, hw, h⟩ => by
  simp at hw; subst hw; exact absurd (h 1 (by simp)).2 (by omega)

end test.reflexive
