import Mathlib.Control.Monad.Writer
import LeanSignals

/-!
Follow the example from ntaylor.ca and make a vending machine.
-/
namespace VendingMachine

inductive Flavor where
  | Orange
  | LemonLime
deriving Repr

structure VMState where
  coins : Nat
  dispensed : Option Flavor
  numOrange : Nat
  numLL : Nat
deriving Repr

instance : ToString VMState where
  toString s := s!"coins = {s.coins}, numOrange = {s.numOrange}, numLL = {s.numLL}"

def init : VMState := {
  coins := 0, dispensed := none, numOrange := 5, numLL := 5
}

inductive VMAction where
  | DropCoin
  | Choose : Flavor → VMAction
  | TakeItem
  | Restock
deriving Repr

@[simp]
def validAction (s : VMState) (a : VMAction) : Prop :=
  match a with
  | .DropCoin          => True
  | .Restock           => True
  | .Choose .Orange    => s.coins >= 2 ∧ s.numOrange > 0
  | .Choose .LemonLime => s.coins >= 2 ∧ s.numLL > 0
  | .TakeItem          => Option.isSome s.dispensed

instance (s : VMState) (a : VMAction) : Decidable (validAction s a) := by
  simp only [validAction] ; split <;> infer_instance

def vmStep (s : VMState) (a : VMAction) (H : validAction s a) : VMState :=
  match a with
  | .DropCoin        => { s with coins := s.coins + 1 }
  | .TakeItem        => { s with dispensed := none }
  | .Choose .Orange  => { s with
    coins     := s.coins - 2,
    numOrange := s.numOrange - 1
    dispensed := some .Orange,
  }
  | .Choose .LemonLime => { s with
    coins     := s.coins - 2,
    numLL     := s.numLL - 1
    dispensed := some .LemonLime,
  }
  | .Restock         => init

abbrev Fragment := List VMState

abbrev TSM m α := WriterT Fragment (StateT VMState (ExceptT String m)) α

def perform {m : Type → Type} [Monad m] (a : VMAction) :
    TSM m Unit := do
  let s ← get
  if h : validAction s a then
    tell [s]
    let s' := vmStep s a h
    set s'
  else Except.error s!"Invalid action {repr a} in state {repr s}"

def take {m : Type → Type} [Monad m] : TSM m Flavor := do
  let s ← get
  if H : validAction s .TakeItem then
    perform .TakeItem
    pure (Option.get s.dispensed H)
  else Except.error s!"Nothing to take in state {repr s}"

def getOrange {m : Type → Type} [Monad m] : TSM m Flavor := do
  perform (.DropCoin)
  perform (.DropCoin)
  perform (.Choose .LemonLime)
  take

abbrev Trace m α := LeanSignals.SignalT Nat m α

def getFragment (init : VMState) (tsm : TSM Id σ) : Trace Id VMState :=
  match (tsm.run init) with
  | .ok ((_, frag), final) =>
    (fun n => if h : n < frag.length then frag.get ⟨n, h⟩ else final)
  | .error e => (fun _ => init)

def orangeTrace : Trace Id VMState := getFragment init getOrange

def initProgram : IO VMState := do
  IO.println "Started Vending machine"
  pure init

def endProgram (s : VMState) : IO Unit := IO.println s!"Program Complete. Machine state is {s}."

end VendingMachine
