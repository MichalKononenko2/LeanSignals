import LeanSignals

namespace LeanSignals.TemporalLogic

notation:max "⌜" p "⌝" => SignalT.now p

@[simp]
def until_then [LT τ] (p1 p2 : SignalT τ Id Prop) : SignalT τ Id Prop :=
  fun t ↦ ∃ t2 : τ, p2 t2 ∧ ∀ t1 : τ, (t < t1 ∧ t1 < t2) → p1 t1

infix:25 " ⋃ " => until_then

@[simp]
def inWindow [Preorder τ] [Add τ] (a b t : τ) (p : SignalT τ Id Prop) : SignalT τ Id Prop :=
  fun s ↦ t + a < s ∧ s < t + b ∧ p s

notation:25 p1:26 " ⋃[" a ", " b "] " p2:26 => fun t ↦ (p1 ⋃ inWindow a b t p2) t

theorem boundedAndBoundlessUntilRelation [Preorder τ] [Add τ] (a b : τ)
    (p1 p2 : SignalT τ Id Prop) :
    (p1 ⋃[a, b] p2) =
      fun t => (p1 ⋃ (inWindow a b t p2)) t := by
  funext t
  simp [until_then, inWindow, and_assoc]

@[simp]
def true : SignalT τ Id Prop := pure True

@[simp]
def not : SignalT τ Id Prop → SignalT τ Id Prop := Function.comp (¬ ·)

notation:24 "¬ " s:25 => not s

@[simp]
def eventually [LT τ] (s : SignalT τ Id Prop) : SignalT τ Id Prop := true ⋃ s

prefix:60 "⋄ " => eventually

notation:60 "⋄[" a ", " b "] " s:61 => true ⋃[a, b] s -- Type this using "\diamond"

@[simp]
def always [LT τ] (s : SignalT τ Id Prop) : SignalT τ Id Prop := ¬ ⋄ (¬ s)

prefix:60 "□ " => always

notation:60 "□[" a ", " b "] " s:61 => ¬ (⋄[a, b] (¬ s)) -- Type this using "\square "


def models (s : SignalT τ m σ) (φ : SignalT τ m σ → Prop) : Prop := φ s
infix:45 " ⊨ " => models -- Type as \models

/-
A system M is a collection of signals. Model-checking involves proving that
all traces in a system satisfy some property. This doesn't need to be a list.
This can be some general monad.
-/
abbrev System τ m σ := List (SignalT τ m σ)

/-
https://people.eecs.berkeley.edu/~sseshia/fmee/lectures/EECS294-98_Spring2014_STL_Lecture.pdf
proposes that a system satisfies a property if the property is satisfied for all traces
in the system.

Thing is, traces in a system should compose. This is equivalent to combining propositions
in a monad.

Monitoring involves computing traces for finite sets of s.
model checking involves checking traces for populations of the system.
Empty traces are satisfied trivially. This is not that big a deal, since any
signal models True.
-/
def systemModels (s : System τ m σ) (φ : SignalT τ m σ → Prop) : Prop := (φ <$> s).foldl And True

end LeanSignals.TemporalLogic
