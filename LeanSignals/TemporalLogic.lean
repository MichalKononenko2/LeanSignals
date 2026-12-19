import LeanSignals

namespace LeanSignals.TemporalLogic

@[simp]
def atom [Zero τ] {m : Type → Type} (p : m σ → Prop) (t : SignalT τ m σ) : Prop := p (t 0)

notation:max "⌜" p "⌝" => atom p

@[simp]
def until_then [LT τ] (p1 p2 : SignalT τ Id Prop) : Prop :=
  ∃ x : τ, ∀ t : τ, (t < x → p1 t) ∧ (p2 x)

infixr:25 " ⋃ " => until_then -- Type this using "\bigcup"

@[simp]
def true : SignalT τ Id Prop := pure True

@[simp]
def not : SignalT τ Id Prop → SignalT τ Id Prop := Function.comp (¬ ·)

/-!
always is not an algebra for the Signal monad. There is no proof
of alg_join for always. Consider a signal like Signal Signal Prop := fun t1 t2 ↦ t1 = t2.
always (s >>= id) is ∀ t, t = t, which is true.
always (always <$> s) is ∀ t1 t2, t1 = t2, which is false (t1 = 0, t2 = 1) is a counterexample.

-/
@[simp]
def always (s : SignalT τ Id Prop) : Prop := ∀ t : τ, (s t)

prefix:60 "□ " => always -- Type this using "\square "

@[simp]
theorem alwaysIsNotAnAlgebra : ∃ s : Signal Nat (Signal Nat Prop),
    ¬ (always (s >>= id) = always (always <$> s)) := by
  let s1 : Signal Nat (Signal Nat Prop) := fun t1 t2 ↦ t1 = t2
  apply Exists.intro s1
  intro ha
  simp [bind, Functor.map] at ha
  have hdiag : ∀ t : Nat, s1 t t := by
    intro t;
    rfl
  have hall := ha.mp hdiag
  exact absurd (hall 0 1) (by decide)

@[simp]
theorem alwaysIsRelatedToUntil [LT τ] {p : SignalT τ Id Prop} :
    □ p = ¬ (true ⋃ not p) := by
  apply propext
  constructor
  · intro hp hx
    rcases hx with ⟨x, hx⟩
    exact (hx x).2 (hp x)
  · intro h t
    by_contra hnp
    exact h ⟨t, fun _ => ⟨fun _ => trivial, hnp⟩⟩

@[simp]
def eventually (s : SignalT τ Id Prop) : Prop := ∃ t : τ, s t

theorem eventuallyIsNotAnAlgebra : ∃ s : Signal Nat (Signal Nat Prop), ¬
    (eventually (s >>= id) = eventually (eventually <$> s)) := by
  let s1 : Signal Nat (Signal Nat Prop) := fun t1 t2 ↦ t1 = 0 ∧ t2 = 1
  apply Exists.intro s1
  intro ha
  simp [bind, Functor.map] at ha
  have hrs : ∃ t t1, s1 t t1 := ⟨0, 1, by decide⟩
  have hdiag := ha.mpr hrs
  rcases hdiag with ⟨t, ht⟩
  have ⟨h0, h1⟩ := ht
  subst h0
  nomatch h1

prefix:60 "⋄ " => eventually -- Type this using "\diamond"

@[simp]
theorem eventuallyIsRelatedToUntil [LT τ] {p : SignalT τ Id Prop} :
    ⋄ p = (true ⋃ p) := by
  apply propext
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, fun _ => ⟨fun _ => trivial, ht⟩⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, (ht t).2⟩



end LeanSignals.TemporalLogic
