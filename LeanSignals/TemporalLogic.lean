import LeanSignals

namespace LeanSignals.TemporalLogic

@[simp]
def atom [Zero τ] {m : Type → Type} (p : m σ → Prop) (t : SignalT τ m σ) : Prop := p (t 0)

notation:max "⌜" p "⌝" => atom p

@[simp]
def until_then {τ : Type} [Preorder τ] [Add τ] (a b : τ)
  (p1 p2 : SignalT τ Id Prop) : SignalT τ Id Prop :=
  fun t ↦ ∃ t2 ∈ Set.Icc (t + a) (t + b), p2 t2 ∧ ∀ t1 ∈ Set.Icc t t2, p1 t1

notation:25 p1:26 " ⋃[" a ", " b "] " p2:26 => until_then a b p1 p2

@[simp]
def true : SignalT τ Id Prop := pure True

@[simp]
def not : SignalT τ Id Prop → SignalT τ Id Prop := Function.comp (¬ ·)

notation:24 "¬ " s:25 => not s

@[simp]
def eventually [Preorder τ] [Add τ] (a b : τ)
  (s : SignalT τ Id Prop) : SignalT τ Id Prop := true ⋃[a, b] s

notation:60 "⋄[" a ", " b "] " s:61 => eventually a b s -- Type this using "\diamond"

@[simp]
def always [Preorder τ] [Add τ] (a b : τ) (s : SignalT τ Id Prop) : SignalT τ Id Prop :=
  ¬ (⋄[a, b] (¬ s))

notation:60 "□[" a ", " b "] " s:61 => always a b s -- Type this using "\square "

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
