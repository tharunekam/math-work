import Entries
def main : IO Unit := do
  for j in [0:80] do
    let mut failed : List Nat := []
    for k in [0:24] do
      let i := 24*j+k
      if !W40FullPairs.single i then failed := i::failed
    IO.println s!"{j} {failed.reverse}"
    (← IO.getStdout).flush
