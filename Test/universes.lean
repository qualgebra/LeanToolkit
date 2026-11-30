import LeanToolkit

/-
  Universe-polymorphic sums.  The constituents must have the same type, universes
  included: here both `Type u → Type v → Type (max u v)`.
-/

namespace test.universes

universe u v

namespace A
inductive Form (P : Type u) (V : Type v) : Type (max u v)
  | prop (p : P)
  | var (x : V)
  | or (φ ψ : Form P V)
def size {P : Type u} {V : Type v} : Form P V → Nat
  | .prop _ => 0
  | .var _ => 0
  | .or φ ψ => size φ + size ψ + 1
end A

namespace B
inductive Form (P : Type u) (V : Type v) : Type (max u v)
  | not (φ : Form P V)
def size {P : Type u} {V : Type v} : Form P V → Nat
  | .not φ => size φ + 1
end B

inductive Form := A.Form |+ B.Form

fnsum size {P : Type u} {V : Type v} : Form P V → Nat := A.size |+ B.size

example : size (.not (.or (.prop 1) (.var "x")) : Form.{0, 0} Nat String) = 2 := rfl

-- the coercions, at any universes
example {P : Type u} {V : Type v} (φ ψ : A.Form P V) :
    ((A.Form.or φ ψ : A.Form P V) : Form P V) = .or (φ : Form P V) ψ := rfl
example (φ : B.Form (Type 3) Nat) : ((B.Form.not φ : B.Form (Type 3) Nat) : Form (Type 3) Nat) =
    .not (φ : Form (Type 3) Nat) := rfl

end test.universes
