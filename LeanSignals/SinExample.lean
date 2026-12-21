import LeanSignals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import LeanSignals.TemporalLogic

open Real

namespace LeanSignals.SinExample

@[simp]
def signalNeverExceedsThreePointFive (s : SignalT ℝ Id ℝ) := ⌜ □[0, 10] (fun x ↦ x < 3.5) <$> s ⌝

theorem sinxIsBounded : signalNeverExceedsThreePointFive (fun t ↦ pure (Real.sin t)) := by
  simp only [
    signalNeverExceedsThreePointFive,
    TemporalLogic.now,
    TemporalLogic.always,
    TemporalLogic.not,
    TemporalLogic.eventually,
    TemporalLogic.true,
    Function.comp_apply,
    TemporalLogic.until_then,
    add_zero,
    zero_add,
    Set.mem_Ioo, and_imp, not_exists, not_and, not_forall]
  intro t ha hb hc
  apply Exists.intro t
  simp only [
    lt_self_iff_false,
    IsEmpty.exists_iff,
    exists_false
  ]
  apply hc
  simp [pure, Functor.map]
  linarith [Real.sin_le_one t]


end LeanSignals.SinExample
