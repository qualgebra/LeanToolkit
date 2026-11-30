import CaseStudy.Boolean
import CaseStudy.Nat
import CaseStudy.STLC
import LeanToolkit

inductive T := Boolean.T |+ Nat.T |+ STLC.T

/--
info:
inductive T : Type
number of parameters: 0
constructors:
T.Bool : T
T.N : T
T.Fn : T → T → T
-/
#guard_msgs in
#print T


inductive Term := Boolean.Term |+ Nat.Term |+ STLC.Term
| isZero (t: Term)

/--
info:
inductive Term : Type
number of parameters: 0
constructors:
Term.True : Term
Term.False : Term
Term.If : Term → Term → Term → Term
Term.Zero : Term
Term.Succ : Term → Term
Term.Pred : Term → Term
Term.V : STLC.Var → Term
Term.Abs : STLC.Var → T → Term → Term
Term.App : Term → Term → Term
Term.isZero : Term → Term
-/
#guard_msgs in
#print Term

fnsum countNodes: Term → Nat := Boolean.countNodes |+ Nat.countNodes |+ STLC.countNodes
| Term.isZero t => 1 + countNodes t

/--
info: def countNodes : Term → Nat :=
fun a => Term.brecOn a countNodes._f
-/
#guard_msgs in
#print countNodes

-- the generated cases are the constituents' own (`STLC.countNodes (.Abs …) = 3 + …`)
example : countNodes (.Abs "x" .Bool (.isZero .Zero)) = 5 := rfl
example : countNodes (.If .True (.Succ .Zero) (.App (.V "f") .False)) = 8 := rfl

inductive Val := Boolean.Val |+ Nat.Val |+ STLC.Val

/--
info:
inductive Val : Term → Prop
number of parameters: 0
constructors:
Val.T : Val Term.True
Val.F : Val Term.False
Val.Z : Val Term.Zero
Val.S : ∀ (v : Term), Val v → Val v.Succ
Val.A : ∀ {t : Term} (x : STLC.Var) (τ : T) (b : Term), Val (Term.Abs x τ t)
-/
#guard_msgs in
#print Val

-- def nonEmpty(t: Term): countNodes t > 0 :=
--   match t with
--   | .True => Boolean.nonEmpty .True
--   | .False => Boolean.nonEmpty .False
--   | .Zero => Nat.nonEmpty .Zero
--   | .V v => STLC.nonEmpty (.V v)
--   | .If c t e => by simp[countNodes, Nat.succ_add]
--   | .Succ t => by simp[countNodes, Nat.succ_add]
--   | .Pred t => by simp[countNodes, Nat.succ_add]
--   | .Abs v τ t => by simp[countNodes]; apply Nat.lt_add_left; apply nonEmpty t
--   | .App t₁ t₂ => by simp[countNodes, Nat.succ_add]
--   | .isZero t => by simp[countNodes, Nat.succ_add]

fnsum notEmpty (t: Term) : countNodes t > 0 := Boolean.notEmpty |+ Nat.notEmpty |+ STLC.notEmpty
| .If c t e   => by simp[countNodes, Nat.succ_add]
| .Succ t     => by simp[countNodes, Nat.succ_add]
| .Pred t     => by simp[countNodes, Nat.succ_add]
| .Abs v τ t  => by simp[countNodes]; apply Nat.lt_add_left; apply notEmpty t
| .App t₁ t₂  => by simp[countNodes, Nat.succ_add]
| .isZero t   => by simp[countNodes, Nat.succ_add]

/--
info: theorem notEmpty : ∀ (t : Term), countNodes t > 0 :=
fun t => Term.brecOn t notEmpty._f
-/
#guard_msgs in
#print notEmpty

/-
def Context := STLC.Var → T

instance: SubType STLC.Context Context where
  coe f := λ x ↦ f x
#check STLC.augment
fnsum augment: STLC.Context → STLC.Var → STLC.T → STLC.Context := STLC.augment
#check STLC.augment
#print STLC.augment
#check augment
#print augment
-/

def Context := STLC.Var → T

instance: SubType STLC.Context Context where
  coe f := λ x ↦ f x

fnsum augment: Context → STLC.Var → T → Context := STLC.augment

/--
info: def augment : Context → STLC.Var → T → Context :=
fun Γ x τ v => if v = x then τ else Γ v
-/
#guard_msgs in
#print augment

inductive TRel: Context → Term → T → Prop := Boolean.TRel |+ Nat.TRel |+ STLC.TRel
| iz: TRel Γ t T.N → TRel Γ (Term.isZero t) T.Bool

/--
info:
inductive TRel : Context → Term → T → Prop
number of parameters: 0
constructors:
TRel.TT : ∀ {_ : Context}, TRel _ Term.True T.Bool
TRel.FF : ∀ {_ : Context}, TRel _ Term.False T.Bool
TRel.If : ∀ {_ : Context} {c t₁ : Term} {τ : T} {t₂ : Term},
  TRel _ c T.Bool → TRel _ t₁ τ → TRel _ t₂ τ → TRel _ (c.If t₁ t₂) τ
TRel.Z : ∀ {_ : Context}, TRel _ Term.Zero T.N
TRel.S : ∀ {_ : Context} {t : Term}, TRel _ t T.N → TRel _ t.Succ T.N
TRel.P : ∀ {_ : Context} {t : Term}, TRel _ t T.N → TRel _ t.Pred T.N
TRel.V : ∀ {Γ : Context} (x : STLC.Var) (τ : T), Γ x = τ → TRel Γ (Term.V x) τ
TRel.Abs : ∀ {Γ : Context} (x : STLC.Var) (b : Term) (τ₁ τ₂ : T),
  TRel (augment Γ x τ₁) b τ₂ → TRel Γ (Term.Abs x τ₁ b) (τ₁.Fn τ₂)
TRel.App : ∀ {Γ : Context} (t₁ t₂ : Term) (τ₁ τ₂ : T), TRel Γ t₁ (τ₁.Fn τ₂) → TRel Γ t₂ τ₁ → TRel Γ (t₁.App t₂) τ₂
TRel.iz : ∀ {Γ : Context} {t : Term}, TRel Γ t T.N → TRel Γ t.isZero T.Bool
-/
#guard_msgs in
#print TRel
