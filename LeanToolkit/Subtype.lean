--
-- Subtype.lean
--
module

public import LeanToolkit.Common
public meta import LeanToolkit.Common

public meta section

namespace LeanToolkit

open Lean Elab Command Lean.Meta Lean.Elab.Term Lean.Meta.SynthInstance

private def getSubTypeRel (i: Instance): TermElabM (Option (Name × Name)) := do
  let env ← getEnv
  let n := i.val.constName!
  let v' := env.find? n
  match v' with
  | none => pure none
  | some v =>
      let w := (Expr.getAppArgs ∘ ConstantInfo.type) v
      let p := Prod.mk (w[0]? >>= Expr.constName?) (w[1]? >>= Expr.constName?)
      match p with
      | ⟨ some x, some y ⟩ => pure $ some ⟨ x, y⟩
      | _ => pure none

--
-- find subtypes and their corresponding super-types in the current environment
-- returns an array of ⟨subtypeName, supertypeName⟩ pairs
--
def findSubTypes: TermElabM (Array (Name × Name)) := do
  let t ← elabTerm (← `(SubType _ _)) none
  let rs ← getInstances t
  rs.filterMapM getSubTypeRel

/-- Record that the function `x` is a constituent of the composed function `y`. -/
def addFnPair(x y: Name): CommandElabM Unit :=
  modifyEnv (subfunctionExt.addEntry · (x, y))

def adjustFnName (env: Environment) (f: Name): Option Expr :=
  (subfunctionExt.getState env).lookup f |>.map (Lean.mkConst ·)

def adjustSubTypeName (env: Environment) (n: Name): List (Name × Name) → Option Expr
| [] => adjustFnName env n
| ⟨tSub, tSuper⟩ :: xs =>
    if n == tSub then some (mkConst tSuper) else
    if tSub.isPrefixOf n then some (mkConst (n.replacePrefix tSub tSuper)) else
    adjustSubTypeName env n xs

/-
  generalizeSubType

  Given a type name, replace it with its super type name if it has a super type.
-/
def generalizeSubType (env: Environment) (n: Name): List (Name × Name) → Option Expr
| [] => adjustFnName env n
| ⟨tSub, tSuper⟩ :: xs =>
    if tSub.isPrefixOf n then
      ((some ∘ Lean.mkConst) (n.replacePrefix tSub tSuper)) else
    generalizeSubType env n xs

end LeanToolkit
