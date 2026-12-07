module
prelude
public import Lean.Environment
public import Lean.Setup
public import Lean.Replay
public import Lean.Util.FoldConsts
public import Init.Data.String.Legacy

open Lean

private def requireConstant (env : Environment) (n : Name) : IO ConstantInfo :=
  match env.toKernelEnv.find? n with
  | some ci => pure ci
  | none => throw <| IO.userError s!"missing authentic declaration {n}"

private def fromModule (data : ModuleData) (n : Name) : IO ConstantInfo := do
  for nm in data.constNames, ci in data.constants do
    if nm == n then return ci
  throw <| IO.userError s!"authentic module lacks {n}"

private partial def closure (env : Environment) (all : Std.HashMap Name ConstantInfo)
    (todo : List Name) (done : Std.HashMap Name ConstantInfo) : IO (Std.HashMap Name ConstantInfo) := do
  match todo with
  | [] => return done
  | n :: rest =>
    if done.contains n || (env.find? n).isSome then return ← closure env all rest done
    let some ci := all[n]? | throw <| IO.userError s!"missing proof dependency {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial proof dependency {n}"
    if let .axiomInfo _ := ci then throw <| IO.userError s!"new axiom forbidden in replay: {n}"
    return ← closure env all (ci.getUsedConstantsAsSet.toList ++ rest) (done.insert n ci)

public def main (args : List String) : IO UInt32 := do
  let [setupPath, originalFile, originalTheorem, newModule, sourceTheorem, resultName, bases, privateProofs] := args
    | throw <| IO.userError "expected setup, original object and theorem, worker module and theorem, and output theorem"
  IO.eprintln "checking pinned setup"
  initSearchPath (← findSysroot)
  let sourceSetup ← ModuleSetup.load setupPath
  IO.eprintln "reading upstream object"
  let parts ← readModuleDataParts #[originalFile]
  let some (officialData, _) := parts[0]? | throw <| IO.userError "missing original public object"
  let orig ← fromModule officialData originalTheorem.toName
  let fullPredicate ← fromModule officialData `Erdos41.NtupleCondition
  let .defnInfo originalDefinition := fullPredicate
    | throw <| IO.userError "the official predicate must be a definition with its genuine body"
  let imports : Array Import := (bases.splitOn ",").toArray.map fun n => { module := n.toName }
  IO.eprintln "reading public module and IR signatures"
  let base ← withImporting do
    let (_, state) ← (importModulesCore imports (globalLevel := .exported) (arts := sourceSetup.importArts)
      (loadIRSig := true)).run
    IO.eprintln "registering public declarations"
    finalizeImport state imports {} 0 false false (level := .exported) (isModule := false) (loadIRSig := true)
  let mut catalog : Std.HashMap Name ConstantInfo := {}
  for m in privateProofs.splitOn "," do
    let some artifacts := sourceSetup.importArts.find? m.toName | throw <| IO.userError s!"no object for {m}"
    let paths := artifacts.oleanParts (inServer := false)
    let some obj := paths[0]? | throw <| IO.userError s!"missing public object for {m}"
    let privatePart := obj.withExtension "olean.private"
    let serverPart := obj.withExtension "olean.server"
    unless (← privatePart.pathExists) && (← serverPart.pathExists) do
      throw <| IO.userError s!"private proof objects missing for {m}"
    let parts ← readModuleDataParts #[obj, serverPart, privatePart]
    let some (full, _) := parts[2]? | throw <| IO.userError "missing private module data"
    for n in full.constNames, ci in full.constants do
      catalog := catalog.insert n ci
  let needed ← closure base catalog ((sourceTheorem.splitOn ",").map String.toName) {}
  IO.eprintln s!"rechecking {needed.size} authentic declarations from {newModule} and its proof dependencies"
  let base ← base.replay needed
  IO.eprintln "checking original definition"
  let env ← match base.addDeclCore 0 200000 (.defnDecl originalDefinition) none (doCheck := true) with
    | .ok verified => pure verified
    | .error _ => throw <| IO.userError "stock kernel rejected the verbatim upstream definition"
  IO.println s!"REPLAYED ORIGINAL DEFINITION {originalDefinition.name}"
  let sources := sourceTheorem.splitOn ","
  let names := resultName.splitOn ","
  if sources.length != names.length then throw <| IO.userError "source and result counts differ"
  for (src, dst) in sources.zip names do
    let candidate ← requireConstant env src.toName
    let .forallE _ originalSet (.forallE _ originalCondition _ _) _ := orig.type
      | throw <| IO.userError "unexpected original signature"
    let .forallE x setType (.forallE b _ body binderB) binderA := candidate.type
      | throw <| IO.userError "unexpected verified signature"
    if originalSet != setType then throw <| IO.userError "the set types differ"
    let nm := dst.toName
    let type := Expr.forallE x setType (.forallE b originalCondition body binderB) binderA
    let value := Expr.const candidate.name (candidate.levelParams.map Level.param)
    let decl := Declaration.thmDecl { name := nm, levelParams := candidate.levelParams, type, value }
    match env.addDeclCore 0 200000 decl none (doCheck := true) with
    | .error _ => throw <| IO.userError s!"Lean kernel rejected {nm}"
    | .ok checked =>
      let final ← requireConstant checked nm
      if final.type != type then throw <| IO.userError "registered type differs"
      IO.println s!"KERNEL PASS {nm}"
      IO.println s!"PROOF CONSTANT {candidate.name}"
      IO.println s!"ORIGINAL HYPOTHESIS {originalCondition}"
      IO.println s!"CHECKED TYPE {type}"
      IO.println s!"ORIGINAL MODULE CONSTANT COUNT {officialData.constants.size}"
  return 0
