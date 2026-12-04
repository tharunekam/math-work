def main (args : List String) : IO Unit := do
  let out ← IO.FS.Handle.mk (args.headD "case.cnf") .write
  let b := args[1]? == some "1"
  let c := args[2]? == some "1"
  let formula := W40Cases.caseCNF b c
  out.putStrLn s!"p cnf 1040 {formula.clauses.size}"
  for clause in formula.clauses do
    let entries := clause.map fun (i,pol) => (if pol then "" else "-") ++ toString (i + 1)
    out.putStrLn (String.intercalate " " (entries ++ ["0"]))
