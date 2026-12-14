def main (args: List String) : IO UInt32 := do
  IO.println s!"Arguments: {args}"
  IO.println "I am ready to begin"
  pure 0
