import SeededCheck
def main : IO Unit := do
  for j in [:138] do
    if !W40Joint.inspectBlock j then throw (IO.userError s!"invalid geometric row block {j}")
  IO.println "All 8,779 geometric table entries validated."
  (← IO.getStdout).flush
  if !W40SeededCheck.closed then throw (IO.userError "some geometric worlds remain")
  IO.println "All 17,329 geometric terminal worlds closed from the normalized seed in 74,055 scheduled visits."
