import TailRows139

def main : IO Unit := do
  IO.println "c Guard: original 278-cell progression constraints and at most 21 red positions"
  IO.println "c Variable k+1 means original zero-based position k is red"
  let pairs := Green17Tight139.borderPairs
  let singles := Green17Tight139.tailRows
  let ordered := Green17Tight139.orderRows
  IO.println s!"p cnf 278 {pairs.length+singles.length+ordered.length}"
  for (a,b) in pairs do IO.println s!"-{a+1} -{b+1} 0"
  for (a,i,j) in singles++ordered do IO.println s!"-{a+1} -{i+1} -{j+1} 0"
