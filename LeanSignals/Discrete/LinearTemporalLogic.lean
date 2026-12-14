import LeanSignals.Discrete.Signal
import LeanSignals.Discrete.SignalT

namespace LeanSignals.Discrete.LinearTemporalLogic

class Algebra (m : Type → Type) [Monad m] (α : Type) (f : m α → α) where
  alg : m α → α := f
  alg_pure : ∀ x : α, alg (pure x) = x
  alg_join : ∀ x : m (m α), alg (x >>= id) = alg (alg <$> x)

@[simp]
def now {α : Type} (s : Signal α) : α := s 0

instance {σ : Type} : (Algebra Signal σ) now where
  alg_pure := by intro s; rfl
  alg_join := by intro x; rfl

@[simp]
def atom (p : σ → Prop) : Signal σ → Prop := now ∘ (Functor.map p)

notation:max "⌜" p "⌝" => atom p

/-!
always is not an algebra for the Signal monad. There is no proof
of alg_join for always. Consider a signal like Signal Signal Prop := fun t1 t2 ↦ t1 = t2.
always (s >>= id) is ∀ t, t = t, which is true.
always (always <$> s) is ∀ t1 t2, t1 = t2, which is false (t1 = 0, t2 = 1) is a counterexample.

-/
@[simp]
def always (s : Signal Prop) : Prop := ∀ t : Nat, s t

prefix:60 "□ " => always -- Type this using "\square "

@[simp]
def eventually (s : Signal Prop) : Prop := ∃ t : Nat, s t

prefix:60 "⋄ " => eventually -- Type this using "\diamond"

@[simp]
def until_then (p1 p2 : Signal Prop) : Signal Prop := fun t ↦ ∃ τ : Nat, (t < τ → p1 t) ∧ (p2 (τ + t))

infixr:25 " ⋃ " => until_then -- Type this using "\bigcup"

@[simp]
def next (s : Signal Prop) : Signal Prop := fun t ↦ s (t + 1)

prefix:60 "○ " => next -- Type this using "\ciw"


end LeanSignals.Discrete.LinearTemporalLogic
