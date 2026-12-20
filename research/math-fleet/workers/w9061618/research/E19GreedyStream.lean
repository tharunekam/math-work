import E19Greedy

open E19Packed

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "expected input and output")
  let source ← IO.FS.readFile input
  let sink ← IO.FS.Handle.mk output .write
  let mut count := 0
  let mut failures := 0
  let mut blocks := 0
  for line in source.splitOn "\n" do
    if line.isEmpty then continue
    let some ms := (line.splitOn " ").mapM String.toNat? | throw (IO.userError "invalid mask")
    match Greedy.colorCode ms with
    | none =>
      failures := failures + 1
      sink.putStrLn s!"{count} failed"
    | some code =>
      if !(Fast.quick 13 (ms, code)) then throw (IO.userError s!"invalid coloring at {count}")
      sink.putStrLn s!"{count} {code}"
    blocks := blocks + (keys ms).length
    count := count + 1
  sink.flush
  IO.println s!"models={count} colored={count-failures} greedy_failures={failures} incidence_blocks={blocks}"
