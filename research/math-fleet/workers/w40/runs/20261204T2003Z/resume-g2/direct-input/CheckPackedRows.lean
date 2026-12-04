import PackedDirect

private def naturalField (s : String) : IO Nat := do
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"invalid natural number {s}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected rows.tsv")
  let text ← IO.FS.readFile path
  let mut counts : Array Nat := #[0,0,0,0]
  let mut rows := 0
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let [id,recS,wireS,maskS] := line.splitOn "\t"
      | throw (IO.userError s!"invalid row {line}")
    let recWord ← naturalField recS
    let wire ← naturalField wireS
    let mask ← naturalField maskS
    unless 0 < mask && mask ≤ 15 do throw (IO.userError s!"invalid mask on row {id}")
    for j in [0:4] do
      if mask.testBit j then
        let units := W40Cases.unitsFor (j<2) (j%2==0)
        unless W40PackedDirect.rowValid units recWord wire do
          throw (IO.userError s!"invalid semantic record on source row {id}, case {j+1}, record {recWord}, wire {wire}")
        counts := counts.modify j (·+1)
    rows := rows+1
  IO.println s!"validated union rows = {rows}; case membership counts = {counts}"
