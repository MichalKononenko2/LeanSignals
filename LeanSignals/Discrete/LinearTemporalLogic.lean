import Mathlib.Basic.Real.Basic
import LeanSignals

namespace LeanSignals.Discrete.LinearTemporalLogic

class Algebra (m : Type → Type) [Monad m] (α : Type) (f : m α → α) where
  alg : m α → α := f
  alg_pure : ∀ x : α, alg (pure x) = x
  alg_join : ∀ x : m (m α), alg (x >>= id) = alg (alg <$> x)


@[simp]
def next (s : Signal Prop) : Signal Prop := fun t ↦ s (t + 1)

prefix:60 "○ " => next -- Type this using "\ciw"




end LeanSignals.Discrete.LinearTemporalLogic
