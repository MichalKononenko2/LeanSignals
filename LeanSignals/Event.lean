import LeanSignals

namespace LeanSignals

structure Event (τ : Type) (α : Type) where
  signal : SignalT τ Id (Option α)
  fires : ∃ t : τ, Option.isSome (signal t)

@[simp]
def snapshot (e : Event τ α) (s : SignalT τ m β) : Event τ (α × m β) := {
  signal := fun t ↦ pure ((e.signal t).run >>= (fun a ↦ (a, s t)))
  fires := by
    obtain ⟨t, ht⟩ := e.fires
    refine ⟨t, ?_⟩
    revert ht
    cases e.signal t <;> simp [Option.isSome, Id.run, Pure.pure]
}

end LeanSignals
