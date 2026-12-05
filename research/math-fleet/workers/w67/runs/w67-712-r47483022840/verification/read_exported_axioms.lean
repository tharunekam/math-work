module
import Lean.Environment
public section
open Lean

/-- Read the transitive axiom entries of an OLean already built by the pinned kernel. The exact
    extension name and entry type are declared in Lean.Util.CollectAxioms at this release. -/
unsafe def main (args : List String) : IO Unit := do
  let file :: names := args | throw <| IO.userError "compiled module and required declarations expected"
  if names.isEmpty then throw <| IO.userError "empty declaration request"
  let (data, _) ← readModuleData file
  let key := "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt".toName
  let some (_,raw) := data.entries.find? (fun e => e.1 == key) | throw <| IO.userError "missing axiom metadata"
  let entries : Array (Name × Array Name) := unsafeCast raw
  for text in names do
    let name := text.toName
    unless data.constNames.contains name do throw <| IO.userError s!"missing declaration {text}"
    let some (_,axs) := entries.find? (fun e => e.1 == name) | throw <| IO.userError s!"missing entry {text}"
    IO.println s!"{name} {axs}"
