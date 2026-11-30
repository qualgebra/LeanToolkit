import LeanToolkit

/-
  A sum as a constituent of another sum: LTL = Prop' |+ (Past |+ Future).  The
  constructors of a sum keep their constituents' field names, so that a sum of sums
  gets distinct field names (`φ ψ`).
-/

namespace test.sumOfSums

namespace Prop'
inductive Formula (P : Type) : Type
  | atom (p : P)
  | not (φ : Formula P)
def size {P : Type} : Formula P → Nat
  | .atom _ => 0
  | .not φ => size φ + 1
end Prop'

namespace Past
inductive Formula (P : Type) : Type
  | since (φ ψ : Formula P)
def size {P : Type} : Formula P → Nat
  | .since φ ψ => size φ + size ψ + 1
end Past

namespace Future
inductive Formula (P : Type) : Type
  | until (φ ψ : Formula P)
def size {P : Type} : Formula P → Nat
  | .until φ ψ => size φ + size ψ + 1
end Future

namespace Temporal
inductive Formula := Past.Formula |+ Future.Formula

/--
info: inductive test.sumOfSums.Temporal.Formula : Type → Type
number of parameters: 1
constructors:
test.sumOfSums.Temporal.Formula.since : {P : Type} → Formula P → Formula P → Formula P
test.sumOfSums.Temporal.Formula.until : {P : Type} → Formula P → Formula P → Formula P
-/
#guard_msgs in
#print Formula

-- the field names are the constituents'
open Lean Meta in
/-- info: [`P, `φ, `ψ] -/
#guard_msgs in
#eval show MetaM _ from do
  forallTelescope (← getConstInfo ``Formula.since).type fun xs _ =>
    xs.toList.mapM fun x => x.fvarId!.getUserName

fnsum size {P : Type} : Formula P → Nat := Past.size |+ Future.size
end Temporal

inductive LTL := Prop'.Formula |+ Temporal.Formula

fnsum size {P : Type} : LTL P → Nat := Prop'.size |+ Temporal.size

example : size (.since (.atom 1) (.until (.not (.atom 2)) (.atom 3)) : LTL Nat) = 3 := rfl

-- coercions along both sums
example (φ ψ : Future.Formula Nat) :
    (((Future.Formula.until φ ψ : Future.Formula Nat) : Temporal.Formula Nat) : LTL Nat) =
      .until ((φ : Temporal.Formula Nat) : LTL Nat) ((ψ : Temporal.Formula Nat) : LTL Nat) :=
  rfl

end test.sumOfSums
