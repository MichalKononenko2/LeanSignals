import LeanSignals.Discrete.Signal

namespace LeanSignals.Discrete

structure Event (α : Type) where
  signal : SignalT Id (Option α)
  fires : ∃ t : Time, Option.isSome (signal t)

structure Circle where
  radius : Float
  position : Float × Float

def circleSignal : SignalT Id Circle := fun t ↦ {
    radius := Float.sin t.toFloat,
    position := (0, 0)
}



end LeanSignals.Discrete
