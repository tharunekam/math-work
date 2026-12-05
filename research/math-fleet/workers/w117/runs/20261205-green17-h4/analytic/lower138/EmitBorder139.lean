import BorderClauses139

def main : IO Unit := do
  IO.println "c Only for original 278-cell models with at most 21 red positions"
  IO.println "c Variable k+1 means original zero-based position k is red"
  IO.println "p cnf 278 324"
  for (a,b) in Green17Tight139.borderPairs do
    IO.println s!"-{a+1} -{b+1} 0"
