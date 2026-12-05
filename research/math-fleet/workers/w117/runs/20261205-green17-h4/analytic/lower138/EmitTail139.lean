import TailRows139

def main : IO Unit := do
  IO.println "c Only for original 278-cell models with at most 21 red positions"
  IO.println "c Variable k+1 means original zero-based position k is red"
  IO.println s!"p cnf 278 {Green17Tight139.tailRows.length}"
  for (a,i,j) in Green17Tight139.tailRows do
    IO.println s!"-{a+1} -{i+1} -{j+1} 0"
