/-
  Enum.lean

  The `enum` command: finite enumeration types.

  ```
  /-- The colours of a traffic light. -/
  enum Colour where
    | red
    | green
    | yellow
    deriving Repr
  ```

  declares `Colour` exactly as `inductive` would, and requires every constructor to be a
  constant (no arguments, no type).  It also provides

  * `DecidableEq Colour` (derived), and
  * `Enumerable Colour`: the list of its values, the constructors in declaration order,
    with which `∀ c : Colour, …` and `∃ c : Colour, …` are decidable (by `decide`).

  Further classes can be listed after `deriving`; `DecidableEq` there is accepted and
  ignored.  Modifiers (`private`, doc comments, attributes) and constructor doc comments
  are passed on to the `inductive`; a private type gets a private instance.

  `Enumerable` only needs Lean's core library.  With Mathlib, a single instance
  `[Enumerable α] [DecidableEq α] : FinEnum α` (`FinEnum.ofNodupList all complete
  nodup`) gives `FinEnum`, and from it `Fintype` and `Finite`, for every enumeration.
-/
module

public import Lean

public section

universe u

namespace LeanToolkit

/-- A type with finitely many values, all of them listed (once) in `all`. -/
class Enumerable (α : Type u) where
  /-- The values, in order. -/
  all : List α
  complete : ∀ x, x ∈ all
  nodup : all.Nodup

namespace Enumerable

variable {α : Type u} [Enumerable α] (p : α → Prop) [DecidablePred p]

/-- `∀ x, p x` is decided by checking every value. -/
instance decidableForall : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ x ∈ (all : List α), p x)
    ⟨fun h x => h x (complete x), fun h x _ => h x⟩

/-- `∃ x, p x` is decided by checking every value. -/
instance decidableExists : Decidable (∃ x, p x) :=
  decidable_of_iff (∃ x ∈ (all : List α), p x)
    ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, complete x, h⟩⟩

end Enumerable

open Lean Parser Command

/-- `enum T where | c₁ | … | cₙ` declares the inductive type `T` with constant
constructors `c₁ … cₙ`, together with `DecidableEq T` and `Enumerable T` (the
constructors, in declaration order).  An optional `deriving C₁, …` derives more
classes. -/
syntax (name := enumCmd) declModifiers "enum " ident (" : " &"Type")? (" where")?
  ctor* (" deriving " ident,+)? : command

/-- The constructors of an `enum`: their names, after checking they take no arguments. -/
meta def enumCtors (ctors : Array (TSyntax ``ctor)) : MacroM (Array Ident) :=
  ctors.mapM fun c => do
    -- `ctor := docComment? "| " declModifiers rawIdent optDeclSig`
    let sig := c.raw[4]
    unless sig[0].getNumArgs == 0 && sig[1].getNumArgs == 0 do
      Macro.throwErrorAt sig "enum: constructors must be constants (no arguments or type)"
    return ⟨c.raw[3]⟩

macro_rules
  | `($mods:declModifiers enum $T:ident $[: Type]? $[where]? $ctors:ctor*
      $[deriving $cls,*]?) => do
    if ctors.isEmpty then Macro.throwErrorAt T "enum: at least one constructor is needed"
    let cs ← enumCtors ctors
    let extra := (cls.map (·.getElems) |>.getD #[]).filter (·.getId != `DecidableEq)
    let classes ← (#[mkIdent `DecidableEq] ++ extra).mapM fun c => `(derivingClass| $c:ident)
    let vals : Array Term ← cs.mapM fun c => `($(mkIdent (T.getId ++ c.getId)):ident)
    let ty ← `($mods:declModifiers inductive $T:ident where $ctors:ctor* deriving $classes,*)
    let val ← `((⟨[$vals,*], (by intro x; cases x <;> decide), (by decide)⟩ :
      LeanToolkit.Enumerable $T))
    -- `declModifiers := docComment? attributes? visibility? …`: a private type gets a
    -- private instance.
    let isPrivate := mods.raw[2].getNumArgs > 0 && mods.raw[2][0].getKind == ``Command.private
    let inst ← if isPrivate then `(private instance : LeanToolkit.Enumerable $T := $val)
      else `(instance : LeanToolkit.Enumerable $T := $val)
    return mkNullNode #[ty, inst]

end LeanToolkit
