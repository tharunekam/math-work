import Lean.Environment
import Lean.PrivateName

open Lean

private def namedDeclarations (data : ModuleData) : Std.HashMap Name ConstantInfo := Id.run do
  let mut result := {}
  for c in data.constants do
    let name := privateToUserName c.name
    if name.getPrefix == `Erdos1052.Support53791.Catalogue then
      result := result.insert name c
  return result

/-- Compare definitions including their values, and statements of the kernel-checked theorems. -/
def main (args : List String) : IO Unit := do
  let [left, right] := args | throw <| IO.userError "Provide historical and rebuilt object directories"
  let suffixes := ["Core", "Hints", "Lookup", "Inputs", "Coverage", "Finite",
                   "Band0", "Band1", "Band2", "Band3", "Band4", "Band5", "Band6", "Band7", ""]
  let names := suffixes.map ("Support53791Catalogue" ++ ·)
  for name in names do
    let (a, _) ← readModuleData (System.FilePath.mk left / (name ++ ".olean"))
    let (b, _) ← readModuleData (System.FilePath.mk right / (name ++ ".olean"))
    unless a.imports == b.imports do throw <| IO.userError s!"Different imports in {name}"
    let lhs := namedDeclarations a
    let rhs := namedDeclarations b
    unless lhs.size == rhs.size do throw <| IO.userError s!"Different direct declarations in {name}"
    let mut definitions := 0
    let mut theorems := 0
    for (n, c) in lhs do
      let some d := rhs.get? n | throw <| IO.userError s!"Missing {n}"
      match c, d with
      | .defnInfo u, .defnInfo v =>
        unless u == v do throw <| IO.userError s!"Definition differs: {n}"
        IO.println s!"declaration {name} def {n}"
        definitions := definitions + 1
      | .thmInfo u, .thmInfo v =>
        unless u.toConstantVal == v.toConstantVal do throw <| IO.userError s!"Theorem statement differs: {n}"
        IO.println s!"declaration {name} theorem {n}"
        theorems := theorems + 1
      | _, _ => throw <| IO.userError s!"Unexpected declaration kind: {n}"
    IO.println s!"total {name} {definitions} {theorems}"
