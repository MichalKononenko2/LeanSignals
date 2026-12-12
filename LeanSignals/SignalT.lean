/-
Copyright (c) 2026 Michal Kononenko. All rights reserved.
Released under MIT License as described in the file LICENSE.
Authors: Michal Kononenko
-/
import Mathlib.Basic.Real.Basic

namespace LeanSignals

abbrev Time := ℝ

@[simp]
def SignalT := ReaderT Time

@[simp]
def SignalT.id {m : Type → Type u} [Monad m] : SignalT m Time := ReaderT.read

@[simp]
def SignalT.translate (s : SignalT m α) : SignalT (SignalT m) α :=
    Function.curry (s ∘ (Function.uncurry (· + ·)))


end LeanSignals
