import Data
def main : IO Unit := do
  if !W40DirectionTable.check W40Joint.members then throw (IO.userError "unrefuted world")
  IO.println "every one of the 17,329 worlds verified by directed geometric propagation"
