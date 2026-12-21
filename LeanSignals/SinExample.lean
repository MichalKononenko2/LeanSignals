import LeanSignals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import LeanSignals.TemporalLogic

open Real

namespace LeanSignals.SinExample

@[simp]
def signalNeverExceedsThreePointFive (s : SignalT ℝ Id ℝ) : Prop :=
  ⌜ □[0, 10] (fun x ↦ x < 3.5) <$> s ⌝

theorem sinxIsBounded : signalNeverExceedsThreePointFive Real.sin := by
  simp only [
    signalNeverExceedsThreePointFive,
    SignalT.now,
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
  simp only [Functor.map]
  linarith [Real.sin_le_one t]

@[simp]
def signalNeverExceedsThreePointFive_V2 (s : SignalT ℝ Id ℝ) : Prop :=
  ⌜ □ (fun x ↦ x < 3.5) <$> s ⌝

theorem sinxIsBounded2 : signalNeverExceedsThreePointFive_V2 Real.sin := by
  simp only [signalNeverExceedsThreePointFive_V2]
  simp only [SignalT.now, TemporalLogic.always_2, TemporalLogic.not,
    TemporalLogic.eventually_2]
  simp only [TemporalLogic.true, Function.comp_apply, Functor.map,
    TemporalLogic.until_then_2]
  rintro ⟨t2, hsin, _htrue⟩
  linarith [Real.sin_le_one t2]




end LeanSignals.SinExample
