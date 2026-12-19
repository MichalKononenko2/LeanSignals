/-
Copyright (c) 2026 Michal Kononenko. All rights reserved.
Released under MIT License as described in the file LICENSE.
Authors: Michal Kononenko
-/
import Mathlib.Basic.Real.Basic

namespace LeanSignals.Continous

abbrev SignalT := ReaderT

@[simp]
def SignalT.id {m : Type u → Type v} [Monad m] : SignalT τ m τ := ReaderT.read

@[simp]
def SignalT.translate [AddMonoid τ] (s : SignalT τ m α) : SignalT τ (SignalT τ m) α :=
    Function.curry (s ∘ (Function.uncurry Add.add))

@[simp]
def SignalT.timeTransform {m : Type → Type} [Bind m] :
    SignalT τ m τ → SignalT τ m α → SignalT τ m α := Bind.kleisliRight

abbrev Signal τ α := SignalT τ Id α

end LeanSignals.Continous
