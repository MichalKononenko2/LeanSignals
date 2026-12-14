import LeanSignals.Discrete.SignalT

namespace LeanSignals.Discrete.LinearTemporalLogic

class Algebra (m : Type → Type) [Monad m] (α : Type) (f : m α → α) where
  alg : m α → α := f
  alg_pure : ∀ x : α, alg (pure x) = x
  alg_join : ∀ x : m (m α), alg (x >>= id) = alg (alg <$> x)

@[simp]
def now {α : Type} {m : Type → Type} (s : SignalT m α) : m α := s 0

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
def always {σ : Type} {m : Type → Type} (s : SignalT m σ) (property : m σ → Prop) : Prop := ∀ t : Nat, property (s t)

prefix:60 "□ " => always -- Type this using "\square "

/-
Of course this is subtle. To prove something about our signal, we need a property, and
that property needs to be computable.
-/
@[simp]
def eventually {σ : Type} {m : Type → Type} (s : SignalT m σ) (property : m σ → Prop) : Prop := ∃ t : Nat, property (s t)

prefix:60 "⋄ " => eventually -- Type this using "\diamond"

@[simp]
def until_then {m : Type → Type} [Applicative m] (p1 p2 : SignalT m Prop) (τ : Time) : SignalT m Prop :=
  fun t ↦ (And <$> (p1 t)) <*> (p2 (t + τ))


infixr:25 " ⋃ " => until_then -- Type this using "\bigcup"

/-
Don't sleep on this construct of +1. It's more valuable than you think.
-/
@[simp]
def next {m : Type → Type} [Functor m] (s : SignalT m Prop) : SignalT m Prop :=
  fun t ↦ (s (t + 1))

prefix:60 "○ " => next -- Type this using "\ciw"


end LeanSignals.Discrete.LinearTemporalLogic
