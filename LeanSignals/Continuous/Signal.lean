/-
Copyright (c) 2026 Michal Kononenko. All rights reserved.
Released under MIT License as described in the file LICENSE.
Authors: Michal Kononenko
-/
import Mathlib.Basic.Real.Basic

namespace LeanSignals

abbrev Time := ℝ

abbrev Signal α := Time → α

@[simp]
def Signal.id : Signal Time := fun t ↦ t

/-
Move a signal backwards and forwards in time by another signal.
-/
@[simp]
def Signal.translate : Signal α → Signal Time → Signal α := Function.comp

instance : (Functor Signal) where
  map := Function.comp

instance : (LawfulFunctor Signal) where
  map_const := by intros; rfl
  id_map := by intros; rfl
  comp_map := by intros; rfl

instance : (Applicative Signal) where
  pure {α : Type} (a : α) : Signal α := fun _ ↦ a
  seq {α β : Type} (f : Signal (α → β)) (s : Unit → Signal α) : Signal β :=
    fun t ↦ (f t) (s () t)

instance : (LawfulApplicative Signal) where
  seqLeft_eq := by intros; rfl
  seqRight_eq := by intros; rfl
  pure_seq := by intros; rfl
  map_pure := by intros; rfl
  seq_pure := by intros; rfl
  seq_assoc := by intros; rfl

instance : (Monad Signal) where
  bind {α β : Type} (s : Signal α) (f : α → Signal β) : Signal β :=
    fun t ↦ f (s t) t

instance : (LawfulMonad Signal) where
  bind_pure_comp := by intros; rfl
  bind_map := by intros; rfl
  pure_bind := by intros; rfl
  bind_assoc := by intros; rfl

end LeanSignals
