import FirstWidthRaw

def main : IO Unit := do
  for c in (Green17FirstZero.sourceAt 135).clauses do
    let values:=c.map fun l => (if l.2 then "" else "-")++toString (l.1+1)
    IO.println (String.intercalate " " (values++["0"]))
