import Mathlib.Basic.Real.Basic
import LeanSignals
import LeanSignals.TemporalLogic

namespace LeanSignals.Discrete.LinearTemporalLogic

@[simp]
def always : SignalT Nat Id Prop → Prop := LeanSignals.TemporalLogic.always

@[simp]
def eventually : SignalT Nat Id Prop → Prop := LeanSignals.TemporalLogic.eventually

@[simp]
def until_then :
  SignalT Nat Id Prop → SignalT Nat Id Prop → Prop := LeanSignals.TemporalLogic.until_then

/-
The natural numbers are the unique free monoid on a single generator up to
isomorphism. That is enough to define the next modality
-/
@[simp]
def next (s : SignalT Nat Id Prop) : SignalT Nat Id Prop := fun t ↦ s (t + 1)

prefix:60 "○ " => next -- Type this using "\ciw"




end LeanSignals.Discrete.LinearTemporalLogic
