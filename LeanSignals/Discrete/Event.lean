import LeanSignals.Discrete.SignalT

namespace LeanSignals.Discrete


structure Event (α : Type) where
  signal : Signal (Option α)
  fires : ∃ t : Time, Option.isSome (signal t)


end LeanSignals.Discrete
