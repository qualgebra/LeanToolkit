import LeanToolkit.Enum

/-
  Tests for the `enum` command.
-/

namespace test.enum

open LeanToolkit

/-- The colours of a traffic light. -/
enum Colour where
  /-- Stop. -/
  | red
  | green
  | yellow
  deriving Repr, Inhabited

-- `DecidableEq` and `Enumerable`, listing the constructors in declaration order.
example : DecidableEq Colour := inferInstance
example : Enumerable.all = [Colour.red, .green, .yellow] := rfl
example : ∀ c : Colour, c = .red ∨ c = .green ∨ c = .yellow := by decide
example : ∃ c : Colour, c ≠ .red ∧ c ≠ .green := by decide
example : ¬ ∀ c : Colour, c = .red := by decide
example (c : Colour) : c ∈ Enumerable.all := Enumerable.complete c

-- Extra `deriving` classes are derived as usual, and doc comments kept.
example : (default : Colour) = .red := rfl
#guard reprStr Colour.green == "test.enum.Colour.green"
open Lean Elab Command in
run_cmd do
  unless (← findDocString? (← getEnv) ``Colour.red) == some "Stop. " do
    throwError "the constructor's doc comment is lost"

-- The short form, an explicit `: Type`, and a redundant `deriving DecidableEq`.
enum Bit | zero | one deriving DecidableEq
enum Unit' : Type where | star
example : (Enumerable.all : List Bit).length = 2 := rfl
example : (Enumerable.all : List Unit') = [.star] := rfl

-- A private enumeration gets a private instance.
private enum Hidden where | a | b
example : (Enumerable.all : List Hidden).length = 2 := rfl

-- Constructors must be constants.
/-- error: enum: constructors must be constants (no arguments or type) -/
#guard_msgs in
enum Bad where
  | a (n : Nat)
  | b

/-- error: enum: constructors must be constants (no arguments or type) -/
#guard_msgs in
enum Bad' where
  | a : Bad'

end test.enum
