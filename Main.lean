import VendingMachine

def main (args : List String) : IO UInt32 := do
  let state ← VendingMachine.initProgram
  VendingMachine.endProgram state
  pure 0
