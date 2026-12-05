import FirstZeroRaw

def main (args : List String) : IO Unit := do
  let some caseId:=args.head?.bind String.toNat? | throw (IO.userError "Expected a numeric case")
  for c in (Green17FirstZero.source caseId true).clauses do
    let values:=c.map fun l => (if l.2 then "" else "-")++toString (l.1+1)
    IO.println (String.intercalate " " (values++["0"]))
