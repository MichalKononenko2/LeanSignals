import LeanSignals.Discrete.Signal
import LeanSignals.Discrete.SignalT
import LeanSignals.Discrete.Event
import Mathlib.Basic.Real.Basic

namespace LeanSignals.Discrete.LinearTemporalLogic

class Algebra (m : Type → Type) [Monad m] (α : Type) (f : m α → α) where
  alg : m α → α := f
  alg_pure : ∀ x : α, alg (pure x) = x
  alg_join : ∀ x : m (m α), alg (x >>= id) = alg (alg <$> x)

@[simp]
def now {m : Type → Type} {α : Type} (s : SignalT m α) : m α := s 0

@[simp]
def atom {m : Type → Type} (p : m σ → Prop) (t : SignalT m σ) : Prop := (p ∘ t) 0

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
theorem alwaysIsNotAnAlgebra : ∃ s : Signal (Signal Prop),
    ¬ (always (s >>= id) = always (always <$> s)) := by
  let s1 : Signal (Signal Prop) := fun t1 t2 ↦ t1 = t2
  apply Exists.intro s1
  intro ha
  simp [bind, Functor.map, id] at ha
  have hdiag : ∀ t : Nat, s1 t t := by
    intro t;
    rfl
  have hall := ha.mp hdiag
  exact absurd (hall 0 1) (by decide)

@[simp]
def eventually (s : Signal Prop) : Prop := ∃ t : Nat, s t

theorem eventuallyIsNotAnAlgebra : ∃ s : Signal (Signal Prop), ¬
    (eventually (s >>= id) = eventually (eventually <$> s)) := by
  let s1 : Signal (Signal Prop) := fun t1 t2 ↦ t1 = 0 ∧ t2 = 1
  apply Exists.intro s1
  intro ha
  simp [bind, Functor.map, id] at ha
  have hrs : ∃ t t1, s1 t t1 := ⟨0, 1, by decide⟩
  have hdiag := ha.mpr hrs
  rcases hdiag with ⟨t, ht⟩
  have ⟨h0, h1⟩ := ht
  subst h0
  nomatch h1

prefix:60 "⋄ " => eventually -- Type this using "\diamond"

@[simp]
def until_then (p1 p2 : Signal Prop) : Signal Prop := fun t ↦ ∃ τ : Nat, (t < τ → p1 t) ∧ (p2 (τ + t))

infixr:25 " ⋃ " => until_then -- Type this using "\bigcup"

@[simp]
def next (s : Signal Prop) : Signal Prop := fun t ↦ s (t + 1)

prefix:60 "○ " => next -- Type this using "\ciw"

@[simp]
def snapshot {m : Type → Type} (e : Event α) (s : SignalT m β) : Event (α × m β) := {
  signal := fun t ↦ pure ((e.signal t).run >>= (fun a ↦ (a, s t)))
  fires := by
    obtain ⟨t, ht⟩ := e.fires
    refine ⟨t, ?_⟩
    revert ht
    cases e.signal t <;> simp [Option.isSome, Id.run, Pure.pure]
}


end LeanSignals.Discrete.LinearTemporalLogic
