import Lean.Environment
import Lean.Util.Sorry

open Lean

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "expected an original compiler .olean"
  let (md, _) ← readModuleData path
  let mut theorems := 0
  let mut bodies := 0
  let mut localAxioms : Array Name := #[]
  let mut placeholders : Array Name := #[]
  for c in md.constants do
    if c.isAxiom then localAxioms := localAxioms.push c.name
    if c.isTheorem then theorems := theorems + 1
    let v := c.value? true
    if v.isSome then bodies := bodies + 1
    if c.type.hasSorry || v.any Expr.hasSorry then placeholders := placeholders.push c.name
  IO.println s!"records={md.constants.size}, theorems={theorems}, bodies={bodies}"
  IO.println s!"local_axiom_introductions={localAxioms}"
  IO.println s!"local_types_or_bodies_mentioning_sorryAx={placeholders}"
  if localAxioms.isEmpty && placeholders.isEmpty then return 0
  return 1
