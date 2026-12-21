import Mathlib.Basic.Real.Basic
import LeanSignals
import LeanSignals.TemporalLogic

namespace LeanSignals.Discrete.LinearTemporalLogic

@[simp]
noncomputable def toSet (τ : Nat) (δ : ℝ) : ℝ × Set ℝ :=
  (τ + δ / 2, Set.Ioo τ (τ + δ))

@[simp]
def standardClockInterval (t : Nat) : ℝ × Set ℝ := (t + 0.5, Set.Ioo t (t + 1))

/-
If we correlate time to a natural number, next has this definition. It
means that in the next clock cycle, which we will define as the open interval
between 1 and 2, the proposition s holds. This is also why the interval
must be open. We do not know exactly what happens at the clock cycle, but
we know what happens shortly afterwards.
-/
@[simp]
def next (s : SignalT Nat Id Prop) : SignalT Nat Id Prop := ⋄[1, 2] s

prefix:60 "○ " => next -- Type this using "\ciw"

end LeanSignals.Discrete.LinearTemporalLogic
