def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected the rows.tsv file name")
  let text ← IO.FS.readFile file
  let mut n := 0
  let mut counts := Array.replicate 10 0
  for line in text.splitOn "\n" do
    if !line.isEmpty then
      let [idx, expected, wire, _] := line.splitOn "\t" | throw (IO.userError "Malformed row")
      let some wanted := expected.toNat? | throw (IO.userError "Invalid geometry record")
      let some packed := wire.toNat? | throw (IO.userError "Invalid numeric wire")
      let got := W40Infer.geometry packed
      if got != wanted then
        throw (IO.userError s!"Canonical row {idx}, wire {packed}: inferred {got}, expected {wanted}")
      let tag := got % 16
      counts := counts.modify tag (·+1)
      n := n + 1
  if n != 14536 then throw (IO.userError s!"Expected 14536 records, read {n}")
  IO.println s!"Checked {n} inferred records across {counts.toList} rows by tag."
