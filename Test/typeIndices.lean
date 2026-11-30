import LeanToolkit

/- The CoeDep instances bind the type indices of their constructors. -/
namespace test.typeIndices

inductive T1: Nat → Type
| C1 : T1 0
| C2 (x: T1 n) : T1 (n+1)

inductive T2: Nat → Type
| C3: T2 1

inductive S := T1 |+ T2

/--
info: inductive test.typeIndices.S : Nat → Type
number of parameters: 0
constructors:
test.typeIndices.S.C1 : S 0
test.typeIndices.S.C2 : {n : Nat} → S n → S (n + 1)
test.typeIndices.S.C3 : S 1
-/
#guard_msgs in
#print S

/--
info: @[instance_reducible] def test.typeIndices.coeDep.S.C1.test.typeIndices.T1 : CoeDep (S 0) S.C1 (T1 0) :=
{ coe := T1.C1 }
-/
#guard_msgs in
#print coeDep.S.C1.test.typeIndices.T1

/-
  S.C2 does not have a CoeDep instance because it is a recursive constructor.
-/

/--
info: @[instance_reducible] def test.typeIndices.coeDep.S.C3.test.typeIndices.T2 : CoeDep (S 1) S.C3 (T2 1) :=
{ coe := T2.C3 }
-/
#guard_msgs in
#print coeDep.S.C3.test.typeIndices.T2

/--
info: def test.typeIndices.coe.test.typeIndices.T1.S : {a : Nat} → T1 a → S a :=
fun {a} x => T1.brecOn x @coe.test.typeIndices.T1.S._f
-/
#guard_msgs in
#print coe.test.typeIndices.T1.S

/--
info: @[instance_reducible] def test.typeIndices.SubType.test.typeIndices.T1.S : {a : Nat} → SubType (T1 a) (S a) :=
fun {a} => { coe := coe.test.typeIndices.T1.S }
-/
#guard_msgs in
#print SubType.test.typeIndices.T1.S

/--
info:
def test.typeIndices.coe.test.typeIndices.T2.S : {a : Nat} → T2 a → S a :=
fun {a} x =>
  match a, x with
  | .(1), T2.C3 => S.C3
-/
#guard_msgs in
#print coe.test.typeIndices.T2.S

/--
info: @[instance_reducible] def test.typeIndices.SubType.test.typeIndices.T2.S : {a : Nat} → SubType (T2 a) (S a) :=
fun {a} => { coe := coe.test.typeIndices.T2.S }
-/
#guard_msgs in
#print SubType.test.typeIndices.T2.S


def x := T1.C1
def y: S 0 := x

def a := T1.C2 x
def b: S 1 := a

end test.typeIndices
