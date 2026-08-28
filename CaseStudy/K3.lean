--
-- Kleene K3 logic (logic of indeterminacy)
--
import LeanToolkit

set_option pp.fieldNotation.generalized false

--class TermOps (α: Type) where
--  count_nodes : α → Nat
--  positiveSize : ∀ x: α, count_nodes x > 0

namespace Bool

inductive Term
| T
| F

def count_nodes (t: Term): Nat :=
1 + match t with
| .T => 1
| .F => 1

theorem positiveSize: ∀x: Term, count_nodes x > 0 :=
by intros x; cases x <;> simp[count_nodes]

end Bool


namespace Indet

inductive Term
| I

def count_nodes(t: Term): Nat :=
1+ match t with
| .I => 1

theorem positiveSize (t: Term): count_nodes t > 0  := by simp[count_nodes]

end Indet

namespace Ops

inductive Term
| Neg (t: Term)
| And (t₁ t₂: Term)
| Or  (t₁ t₂: Term)
| Imp (t₁ t₂: Term)

def count_nodes: Term → Nat
| .Neg t      => 1 + count_nodes t
| .And t₁ t₂  => 1 + count_nodes t₁ + count_nodes t₂
| .Or t₁ t₂   => 1 + count_nodes t₁ + count_nodes t₂
| .Imp t₁ t₂  => 1 + count_nodes t₁ + count_nodes t₂

theorem positiveSize: ∀x: Term, count_nodes x > 0 :=
by
  intros x
  cases x with
  | Neg x   => simp[count_nodes]; rw [Nat.one_add]; simp[Nat.zero_lt_succ]
  | And x y => simp[count_nodes]; rw [Nat.one_add, Nat.succ_add]; simp[Nat.zero_lt_succ]
  | Or x y  => simp[count_nodes]; rw [Nat.one_add, Nat.succ_add]; simp[Nat.zero_lt_succ]
  | Imp x y => simp[count_nodes]; rw [Nat.one_add, Nat.succ_add]; simp[Nat.zero_lt_succ]

end Ops

--namespace BoolLogic
inductive Term := Bool.Term |+ Ops.Term
/--
info:
inductive Term : Type
number of parameters: 0
constructors:
Term.T : Term
Term.F : Term
Term.Neg : Term → Term
Term.And : Term → Term → Term
Term.Or : Term → Term → Term
Term.Imp : Term → Term → Term
-/
#guard_msgs in
#print Term

fn count_nodes: Term → Nat := Bool.count_nodes |+ Ops.count_nodes

/--
info:
def count_nodes : Term → Nat :=
fun x =>
  Term.brecOn x fun x f =>
    (match (motive := (x : Term) → Term.below x → Nat) x with
      | Term.T => fun x => Bool.count_nodes Bool.Term.T
      | Term.F => fun x => Bool.count_nodes Bool.Term.F
      | Term.Imp t₁ t₂ => fun x => 1 + x.1.1 + x.2.1
      | Term.Or t₁ t₂ => fun x => 1 + x.1.1 + x.2.1
      | Term.And t₁ t₂ => fun x => 1 + x.1.1 + x.2.1
      | Term.Neg t => fun x => 1 + x.1)
      f
-/
#guard_msgs in
#print count_nodes

fn positiveSize(x: Term): count_nodes x > 0 := Bool.positiveSize |+ Ops.positiveSize
| .Neg x   => by simp[count_nodes]; rw [Nat.one_add]; simp[Nat.zero_lt_succ]
| .And x y => by simp[count_nodes]; rw [Nat.one_add, Nat.succ_add]; simp[Nat.zero_lt_succ]
| .Or x y  => by simp[count_nodes]; rw [Nat.one_add, Nat.succ_add]; simp[Nat.zero_lt_succ]
| .Imp x y => by simp[count_nodes]; rw [Nat.one_add, Nat.succ_add]; simp[Nat.zero_lt_succ]

/--
info:
def positiveSize : ∀ (x : Term), count_nodes x > 0 :=
fun x =>
  match x with
  | Term.Neg x =>
    Eq.mpr (id gt_iff_lt._simp_1)
      (Eq.mpr (id (congrArg (fun _a => 0 < _a) (Nat.one_add (count_nodes x))))
        (of_eq_true (Nat.zero_lt_succ._simp_1 (count_nodes x))))
  | Term.And x y =>
    Eq.mpr (id gt_iff_lt._simp_1)
      (Eq.mpr (id (congrArg (fun _a => 0 < _a + count_nodes y) (Nat.one_add (count_nodes x))))
        (Eq.mpr (id (congrArg (fun _a => 0 < _a) (Nat.succ_add (count_nodes x) (count_nodes y))))
          (of_eq_true (Nat.zero_lt_succ._simp_1 (count_nodes x + count_nodes y)))))
  | Term.Or x y =>
    Eq.mpr (id gt_iff_lt._simp_1)
      (Eq.mpr (id (congrArg (fun _a => 0 < _a + count_nodes y) (Nat.one_add (count_nodes x))))
        (Eq.mpr (id (congrArg (fun _a => 0 < _a) (Nat.succ_add (count_nodes x) (count_nodes y))))
          (of_eq_true (Nat.zero_lt_succ._simp_1 (count_nodes x + count_nodes y)))))
  | Term.Imp x y =>
    Eq.mpr (id gt_iff_lt._simp_1)
      (Eq.mpr (id (congrArg (fun _a => 0 < _a + count_nodes y) (Nat.one_add (count_nodes x))))
        (Eq.mpr (id (congrArg (fun _a => 0 < _a) (Nat.succ_add (count_nodes x) (count_nodes y))))
          (of_eq_true (Nat.zero_lt_succ._simp_1 (count_nodes x + count_nodes y)))))
  | Term.T => Bool.positiveSize Bool.Term.T
  | Term.F => Bool.positiveSize Bool.Term.F
-/
#guard_msgs in
#print positiveSize

inductive K3Term := Bool.Term |+ Indet.Term |+ Ops.Term

/--
info:
inductive K3Term : Type
number of parameters: 0
constructors:
K3Term.T : K3Term
K3Term.F : K3Term
K3Term.I : K3Term
K3Term.Neg : K3Term → K3Term
K3Term.And : K3Term → K3Term → K3Term
K3Term.Or : K3Term → K3Term → K3Term
K3Term.Imp : K3Term → K3Term → K3Term
-/
#guard_msgs in
#print K3Term

/--
info:
def coe.Bool.Term.K3Term : Bool.Term → K3Term :=
fun x =>
  match x with
  | Bool.Term.T => K3Term.T
  | Bool.Term.F => K3Term.F
-/
#guard_msgs in
#print coe.Bool.Term.K3Term

/--
info:
def SubType.Bool.Term.K3Term : SubType Bool.Term K3Term :=
{ coe := coe.Bool.Term.K3Term }
-/
#guard_msgs in
#print SubType.Bool.Term.K3Term

/--
info:
def coeDep.K3Term.T.Bool.Term : CoeDep K3Term K3Term.T Bool.Term :=
{ coe := Bool.Term.T }
-/
#guard_msgs in
#print coeDep.K3Term.T.Bool.Term

fn K3count_nodes: K3Term → Nat := Bool.count_nodes |+ Indet.count_nodes |+ Ops.count_nodes

/--
info:
def K3count_nodes : K3Term → Nat :=
fun x =>
  K3Term.brecOn x fun x f =>
    (match (motive := (x : K3Term) → K3Term.below x → Nat) x with
      | K3Term.T => fun x => Bool.count_nodes Bool.Term.T
      | K3Term.F => fun x => Bool.count_nodes Bool.Term.F
      | K3Term.I => fun x => Indet.count_nodes Indet.Term.I
      | K3Term.Imp t₁ t₂ => fun x => 1 + x.1.1 + x.2.1
      | K3Term.Or t₁ t₂ => fun x => 1 + x.1.1 + x.2.1
      | K3Term.And t₁ t₂ => fun x => 1 + x.1.1 + x.2.1
      | K3Term.Neg t => fun x => 1 + x.1)
      f
-/
#guard_msgs in
#print K3count_nodes

fn K3positiveSize(x: Term): count_nodes x > 0 := Bool.positiveSize |+ Indet.positiveSize |+ Ops.positiveSize
| .Neg x   => by simp[count_nodes]; rw [Nat.one_add]; simp[Nat.zero_lt_succ]
| .And x y => by simp[count_nodes]; rw [Nat.one_add, Nat.succ_add]; simp[Nat.zero_lt_succ]
| .Or x y  => by simp[count_nodes]; rw [Nat.one_add, Nat.succ_add]; simp[Nat.zero_lt_succ]
| .Imp x y => by simp[count_nodes]; rw [Nat.one_add, Nat.succ_add]; simp[Nat.zero_lt_succ]

/--
info:
def K3positiveSize : ∀ (x : Term), count_nodes x > 0 :=
fun x =>
  match x with
  | Term.Neg x =>
    Eq.mpr (id gt_iff_lt._simp_1)
      (Eq.mpr (id (congrArg (fun _a => 0 < _a) (Nat.one_add (count_nodes x))))
        (of_eq_true (Nat.zero_lt_succ._simp_1 (count_nodes x))))
  | Term.And x y =>
    Eq.mpr (id gt_iff_lt._simp_1)
      (Eq.mpr (id (congrArg (fun _a => 0 < _a + count_nodes y) (Nat.one_add (count_nodes x))))
        (Eq.mpr (id (congrArg (fun _a => 0 < _a) (Nat.succ_add (count_nodes x) (count_nodes y))))
          (of_eq_true (Nat.zero_lt_succ._simp_1 (count_nodes x + count_nodes y)))))
  | Term.Or x y =>
    Eq.mpr (id gt_iff_lt._simp_1)
      (Eq.mpr (id (congrArg (fun _a => 0 < _a + count_nodes y) (Nat.one_add (count_nodes x))))
        (Eq.mpr (id (congrArg (fun _a => 0 < _a) (Nat.succ_add (count_nodes x) (count_nodes y))))
          (of_eq_true (Nat.zero_lt_succ._simp_1 (count_nodes x + count_nodes y)))))
  | Term.Imp x y =>
    Eq.mpr (id gt_iff_lt._simp_1)
      (Eq.mpr (id (congrArg (fun _a => 0 < _a + count_nodes y) (Nat.one_add (count_nodes x))))
        (Eq.mpr (id (congrArg (fun _a => 0 < _a) (Nat.succ_add (count_nodes x) (count_nodes y))))
          (of_eq_true (Nat.zero_lt_succ._simp_1 (count_nodes x + count_nodes y)))))
  | Term.T => Bool.positiveSize Bool.Term.T
  | Term.F => Bool.positiveSize Bool.Term.F
-/
#guard_msgs in
#print K3positiveSize
