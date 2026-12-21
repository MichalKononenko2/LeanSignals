import LeanSignals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import LeanSignals.TemporalLogic

open Real

namespace LeanSignals.SinExample

@[simp]
def signalNeverExceedsThreePointFive (s : SignalT ℝ Id ℝ) := ⌜ □[0, 10] (fun x ↦ x < 3.5) <$> s ⌝

theorem sinxIsBounded : signalNeverExceedsThreePointFive (fun t ↦ pure (Real.sin t)) := by
  simp [pure, Functor.map]
  intro t ha hb hc
  apply Exists.intro (t / 2)
  apply And.intro
  {
    linarith
  }
  {
    apply And.intro
    {
      linarith
    }
    {
      intro hd

    }
  }


end LeanSignals.SinExample
