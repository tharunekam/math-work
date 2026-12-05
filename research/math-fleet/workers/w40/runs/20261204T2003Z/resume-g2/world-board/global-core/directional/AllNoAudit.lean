import Common
def main : IO Unit := do
  if !W40Joint.closed then throw (IO.userError "unrefuted world")
  IO.println "every one of the 17,329 worlds verified by undirected geometric propagation"
