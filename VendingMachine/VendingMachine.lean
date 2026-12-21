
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

  def init : VMState := {
    coins := 0, dispensed := none, numOrange := 5, numLL := 5
  }

  inductive VMAction where
    | DropCoin
    | Choose : Flavor → VMAction
    | TakeItem
    | Restock
  deriving Repr

  def vmStep (s : VMState) (a : VMAction) : VMState :=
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

end VendingMachine
