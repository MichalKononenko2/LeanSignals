import LeanSignals.Discrete.Signal

namespace LeanSignals.Discrete.LinearTemporalLogic

  @[simp]
  def now {σ : Type} (s : Signal σ) := s 0

end LeanSignals.Discrete.LinearTemporalLogic
