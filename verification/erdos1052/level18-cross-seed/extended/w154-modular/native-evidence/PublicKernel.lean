module

public import Lean.Replay
public import Lean.Setup

/-! Replay the complete private theorem proof against genuine public-module interfaces. -/
open Lean

/-- Run the stock kernel replay on a module's private proof data using its public dependencies. -/
public unsafe def main (args : List String) : IO Unit := do
  let [target, theoremName, setup] := args | throw <| IO.userError "usage: PublicKernel module theorem setup"
  initSearchPath (← findSysroot)
  let module := target.toName
  let path ← findOLean module
  let config ← ModuleSetup.load setup
  let files := #[path, OLeanLevel.server.adjustFileName path, OLeanLevel.private.adjustFileName path]
  let parts ← readModuleDataParts files
  let some (mod, _) := parts[0]? | throw <| IO.userError "missing public module"
  let some (privateData, _) := parts[2]? | throw <| IO.userError "missing private proof payload"
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for name in privateData.constNames, ci in privateData.constants do
    constants := constants.insert name ci
  let some (.thmInfo _) := constants.get? theoremName.toName
    | throw <| IO.userError "expected actual theorem proof in private data"
  let env ← importModules mod.imports {} (trustLevel := 0) (loadExts := false)
      (level := .exported) (arts := config.importArts)
  let env' ← env.replay constants
  IO.println s!"stock kernel replay accepted {theoremName} from {module} ({constants.size} declarations)"
  env'.freeRegions
