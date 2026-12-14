import Mathlib.Basic.Real.Basic
import LeanSignals.Signal

namespace LeanSignals

structure Event (α : Type) where
  f : Time → (Option α)
  fires : ∃ t : ℝ, (f t).isSome


/-
We want to define an event as something that has a precondition and a
postcondition.

We're also going to follow https://conal.net/papers/icfp97/icfp97.pdf and treat
events as objects that add or remove constraints. In Lean4, constraints map very
nicely to propositions.
-/
structure LawfulEvent {σ : Type} where
  s : Signal σ
  firingTime : Time
  preCondition: σ → Prop
  postCondition: σ → Prop
  preConditionHolds : ∀ t : Time, t < firingTime → preCondition (s t)
  postConditionHolds : ∀ t : Time, t > firingTime → postCondition (s t)


end LeanSignals
