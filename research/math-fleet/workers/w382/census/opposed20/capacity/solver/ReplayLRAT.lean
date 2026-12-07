import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT

open Std.Sat Std.Tactic.BVDecide

/-- Parse a canonical DIMACS file and require an exact byte-for-byte round trip
through the upstream Lean serializer. Its variable zero denotes DIMACS one. -/
def readFormula (input : String) : IO (CNF Nat) := do
  let mut clauses : Array (CNF.Clause Nat) := #[]
  for line in (input.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let tokens := (line.splitOn " ").filter (fun word => !word.isEmpty)
    match tokens.reverse with
    | "0" :: reversed =>
      let mut row : CNF.Clause Nat := []
      for token in reversed do
        let some value := token.toInt? | throw (IO.userError "Invalid DIMACS literal")
        if value == 0 then throw (IO.userError "Unexpected zero literal")
        row := (value.natAbs-1, decide (0 < value)) :: row
      clauses := clauses.push row
    | _ => throw (IO.userError "Unterminated DIMACS clause")
  let formula : CNF Nat := ⟨clauses⟩
  if formula.dimacs != input then throw (IO.userError "DIMACS round trip failed")
  return formula

def main (args : List String) : IO UInt32 := do
  let [cnf, lrat] := args | throw (IO.userError "Expected formula and LRAT paths")
  let formula ← readFormula (← IO.FS.readFile cnf)
  let proof ← LRAT.loadLRATProof lrat
  let ok := LRAT.check proof formula
  IO.println s!"LRAT_CHECK clauses={formula.clauses.size} actions={proof.size} accepted={ok}"
  return if ok then 0 else 1
