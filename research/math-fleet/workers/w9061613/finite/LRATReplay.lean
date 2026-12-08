import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat
open Std.Tactic.BVDecide

def decodeCNF (contents : String) : Except String (CNF Nat) := do
  let mut rows := #[]
  for row in contents.splitOn "\n" do
    if row.isEmpty || row.startsWith "p " || row.startsWith "c " then continue
    let vals := row.splitOn " "
    let mut lits : List (Nat × Bool) := []
    for s in vals do
      if s.isEmpty || s == "0" then continue
      let some x := s.toInt? | throw s!"bad literal {s}"
      if x == 0 then throw "unexpected zero"
      lits := (x.natAbs-1,x>0) :: lits
    let clause := lits.reverse
    let fields := clause.map fun (v, positive) => if positive then toString (v + 1) else "-" ++ toString (v + 1)
    unless String.intercalate " " (fields ++ ["0"]) == row do throw "clause did not round-trip"
    rows := rows.push clause
  return ⟨rows⟩

def main (args : List String) : IO Unit := do
  let [cnfPath, proofPath] := args | throw (IO.userError "expected CNF and LRAT")
  let input ← IO.FS.readFile cnfPath
  let cnf ← IO.ofExcept (decodeCNF input)
  IO.println s!"all DIMACS clauses round-tripped, {cnf.clauses.size} clauses"
  let proof ← LRAT.loadLRATProof proofPath
  IO.println s!"parsed {proof.size} LRAT actions"
  unless LRAT.check proof cnf do throw (IO.userError "the standard Lean LRAT checker rejected the proof")
  IO.println "Std.Tactic.BVDecide.LRAT.check = true"
