import Formula204
open Green17Prefix204
def main : IO Unit := do
  let stream ← IO.getStdout
  let f := formula
  stream.putStrLn s!"p cnf {prefixId 204 17+1} {f.clauses.size}"
  for row in f.clauses do
    let terms := row.map fun (v,b) => (if b then "" else "-") ++ toString (v+1)
    stream.putStrLn ((String.intercalate " " terms) ++ " 0")
