import CoverBase
def main : IO Unit := do
  let nodes := W40FullCover.nodes
  let bad := nodes.flatMap fun n => (nodes.filter fun m => !W40FullCover.ruled n m).map fun m => (n,m)
  IO.println s!"{nodes.length} {nodes.length * nodes.length} {bad}"
  if !bad.isEmpty then throw (IO.userError "uncovered pair")
