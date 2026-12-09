/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Ullrich
-/
module

public meta import Lean.CoreM
public meta import Lean.Replay

public meta section

open Lean

unsafe def replayFromImports (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  -- Load all module data parts (exported, server, private)
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let setup ← ModuleSetup.load "setup.json"
  let (_, s) ← importModulesCore mod.imports .exported setup.importArts |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (level := .exported) (isModule := true)
  let mut newConstants := {}
  -- Collect constants from last ("most private") part, which subsumes all prior ones
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  for n in #[`MidpointRegularFiber.constant_of_regular_value,
      `MidpointRegularFiber.constant_of_injective_symbol] do
    match newConstants[n]? with
    | some (.thmInfo _) => pure ()
    | _ => throw <| IO.userError s!"target {n} is missing its theorem body"
  let env' ← env.replay newConstants
  env'.freeRegions

/-- Replay the private theorem bodies against their canonical public imports. -/
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  replayFromImports `RegularFiberRigidity
  IO.println "Kernel replay accepted both target theorem bodies."
