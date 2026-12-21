/-
Copyright (c) 2026 Michal Kononenko. All rights reserved.
Released under MIT License as described in the file LICENSE.
Authors: Michal Kononenko
-/
import Mathlib.Basic.Real.Basic

namespace LeanSignals

abbrev SignalT := ReaderT

@[simp]
def SignalT.id [Monad m] : SignalT τ m τ := ReaderT.read

@[simp]
def SignalT.translate [Add τ] (s : SignalT τ m α) : SignalT τ (SignalT τ m) α :=
    Function.curry (s ∘ (Function.uncurry Add.add))

@[simp]
def SignalT.timeTransform [Bind m] :
    SignalT τ m τ → SignalT τ m α → SignalT τ m α := Bind.kleisliRight

instance [Zero τ] [Pure m] : (Zero (SignalT τ m τ)) where
    zero := fun _ ↦ pure Zero.zero

@[simp]
def SignalT.now [Zero τ] (s : SignalT τ m α) : m α := s 0

abbrev Signal τ α := SignalT τ Id α

abbrev DiscreteSignalT m α := SignalT Nat m α
abbrev DiscreteSignal α := Signal Nat α

abbrev ContinousSignalT m α := SignalT ℝ m α
abbrev ContinuousSignal α := SignalT ℝ Id α


end LeanSignals
