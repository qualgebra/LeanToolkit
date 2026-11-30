import LeanToolkit

/-
  Composing functions whose arguments are only some of those of the composed function:
  a propositional semantics over a labelling `L` and a branching-time one that also
  takes the transition relation `R` compose into CTL's.
-/

namespace test.extraArgs

namespace Prop'

inductive Formula (P : Type) : Type
  | atom (p : P)
  | not (φ : Formula P)
  | or (φ ψ : Formula P)

/-- Truth at a point labelled by `L`. -/
def Sat {S P : Type} (L : S → P → Prop) : S → Formula P → Prop
  | s, .atom p => L s p
  | s, .not φ => ¬ Sat L s φ
  | s, .or φ ψ => Sat L s φ ∨ Sat L s ψ

/-- The number of connectives (no arguments besides the formula). -/
def size {P : Type} : Formula P → Nat
  | .atom _ => 0
  | .not φ => size φ + 1
  | .or φ ψ => size φ + size ψ + 1

theorem atom_iff {S P : Type} (L : S → P → Prop) (s : S) (p : P) :
    Sat L s (.atom p) ↔ L s p := Iff.rfl

end Prop'

namespace Branching

inductive Formula (P : Type) : Type
  | AX (φ : Formula P)
  | EX (φ : Formula P)

def Sat {S P : Type} (R : S → S → Prop) (L : S → P → Prop) : S → Formula P → Prop
  | s, .AX φ => ∀ t, R s t → Sat R L t φ
  | s, .EX φ => ∃ t, R s t ∧ Sat R L t φ

def size {P : Type} : Formula P → Nat
  | .AX φ => size φ + 1
  | .EX φ => size φ + 1

end Branching

inductive CTL := Prop'.Formula |+ Branching.Formula

namespace CTL

-- `Prop'.Sat` does not take `R`: its recursive calls pass it along
fnsum Sat {S P : Type} (R : S → S → Prop) (L : S → P → Prop) : S → CTL P → Prop :=
  Prop'.Sat |+ Branching.Sat

-- the generated cases
example (R : Nat → Nat → Prop) (L : Nat → Unit → Prop) (s : Nat) (φ ψ : CTL Unit) :
    Sat R L s (.or φ ψ) ↔ Sat R L s φ ∨ Sat R L s ψ := Iff.rfl
example (R : Nat → Nat → Prop) (L : Nat → Unit → Prop) (s : Nat) (φ : CTL Unit) :
    Sat R L s (.EX φ) ↔ ∃ t, R s t ∧ Sat R L t φ := Iff.rfl

/-- Two states, `0 → 1 → 1`, with `p` true in `1` only. -/
def R (s t : Nat) : Prop := t = 1 ∧ s ≤ 1
def L (s : Nat) (p : Unit) : Prop := s = 1 ∧ p = ()

example : Sat R L 0 (.AX (.atom ())) := fun _ h => ⟨h.1, rfl⟩
example : Sat R L 0 (.EX (.or (.atom ()) (.not (.atom ())))) := ⟨1, ⟨rfl, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
example : ¬ Sat R L 0 (.atom ()) := fun h => absurd h.1 (by omega)

-- the composed function may take fewer arguments too: here none besides the formula
fnsum size {P : Type} : CTL P → Nat := Prop'.size |+ Branching.size

example : size (.AX (.or (.atom 1) (.not (.atom 2))) : CTL Nat) = 3 := rfl

-- a theorem taking only some of the arguments is called with those (its statement must
-- not mention a constituent function that takes fewer arguments than its composite)
theorem Prop'.size_nonneg {P : Type} (φ : Prop'.Formula P) : 0 ≤ Prop'.size φ := Nat.zero_le _

fnsum size_nonneg {P : Type} (_n : Nat) (φ : CTL P) : 0 ≤ size φ := Prop'.size_nonneg
  | .not _ | .or _ _ | .AX _ | .EX _ => Nat.zero_le _

example : 0 ≤ size (.atom 1 : CTL Nat) := size_nonneg 5 _

-- the arguments must come in the same order
def Prop'.Sat' {S P : Type} (L : S → P → Prop) : Prop'.Formula P → S → Prop
  | .atom p, s => L s p
  | .not φ, s => ¬ Sat' L φ s
  | .or φ ψ, s => Sat' L φ s ∨ Sat' L ψ s

/--
error: Incompatible function types:
  {S P : Type} → (S → P → Prop) → Prop'.Formula P → S → Prop
and
  {S P : Type} → (S → S → Prop) → (S → P → Prop) → S → CTL P → Prop
The arguments of test.extraArgs.CTL.Prop'.Sat' must be some of those of Sat', in the same order, and its result type that of Sat'.
-/
#guard_msgs in
fnsum Sat' {S P : Type} (R : S → S → Prop) (L : S → P → Prop) : S → CTL P → Prop :=
  Prop'.Sat' |+ Branching.Sat

end CTL

/-! The same propositional semantics, over the positions of a sequence: its implicit
`S` (which the composed function does not take) is solved by unification, `S := Nat`. -/

namespace Linear

inductive Formula (P : Type) : Type
  | next (φ : Formula P)

def Sat {P : Type} (σ : Nat → P → Prop) : Nat → Formula P → Prop
  | i, .next φ => Sat σ (i + 1) φ

end Linear

inductive LTL := Prop'.Formula |+ Linear.Formula

namespace LTL

fnsum Sat {P : Type} (σ : Nat → P → Prop) : Nat → LTL P → Prop := Prop'.Sat |+ Linear.Sat

example (σ : Nat → Nat → Prop) (i : Nat) (φ : LTL Nat) :
    Sat σ i (.not (.next φ)) ↔ ¬ Sat σ (i + 1) φ := Iff.rfl
example : Sat (fun i p => i = p) 0 (.next (.atom 1)) := rfl

end LTL

end test.extraArgs
