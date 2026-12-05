import FirstZeroRaw

def main (args : List String) : IO Unit := do
  let w := args == ["windows"]
  for c in (Green17FirstZero.source 1 w).clauses do
    let values := c.map fun l => (if l.2 then "" else "-")++toString (l.1+1)
    IO.println (String.intercalate " " (values++["0"]))
