module
prelude
public import Lean.Environment
public import Lean.Setup

open Lean

private def requireConstant (env : Environment) (n : Name) : IO ConstantInfo :=
  match env.find? n with
  | some ci => pure ci
  | none => throw <| IO.userError s!"missing authentic declaration {n}"

private def fromModule (data : ModuleData) (n : Name) : IO ConstantInfo := do
  for nm in data.constNames, ci in data.constants do
    if nm == n then return ci
  throw <| IO.userError s!"authentic module lacks {n}"

public def main (args : List String) : IO UInt32 := do
  let [setupPath, originalFile, originalTheorem, newModule, sourceTheorem, resultName] := args
    | throw <| IO.userError "expected setup, original object and theorem, worker module and theorem, and output theorem"
  initSearchPath (← findSysroot)
  let sourceSetup ← ModuleSetup.load setupPath
  let parts ← readModuleDataParts #[originalFile]
  let some (officialData, _) := parts[0]? | throw <| IO.userError "missing original public object"
  let orig ← fromModule officialData originalTheorem.toName
  let fullPredicate ← fromModule officialData `Erdos41.NtupleCondition
  let .defnInfo originalDefinition := fullPredicate
    | throw <| IO.userError "the official predicate must be a definition with its genuine body"
  let imports : Array Import := #[{ module := newModule.toName }]
  let base ← importModules imports {} 0 (loadExts := false) (level := .exported) (arts := sourceSetup.importArts)
  let env ← match base.addDeclCore 0 200000 (.defnDecl originalDefinition) none (doCheck := true) with
    | .ok verified => pure verified
    | .error _ => throw <| IO.userError "stock kernel rejected the verbatim upstream definition"
  IO.println s!"REPLAYED ORIGINAL DEFINITION {originalDefinition.name}"
  let candidate ← requireConstant env sourceTheorem.toName
  let .app (.app (.const iffName levels) _) right := candidate.type
    | throw <| IO.userError "expected an equivalence with the whole original theorem on the left"
  if iffName != `Iff then throw <| IO.userError "candidate is not an equivalence"
  let nm := resultName.toName
  let type := mkApp2 (.const iffName levels) orig.type right
  let value := Expr.const candidate.name (candidate.levelParams.map Level.param)
  let decl := Declaration.thmDecl { name := nm, levelParams := candidate.levelParams, type, value }
  match env.addDeclCore 0 200000 decl none (doCheck := true) with
  | .error _ => throw <| IO.userError s!"Lean kernel rejected {nm}"
  | .ok checked =>
    let final ← requireConstant checked nm
    if final.type != type then throw <| IO.userError "registered type differs"
    IO.println s!"KERNEL PASS {nm}"
    IO.println s!"PROOF CONSTANT {candidate.name}"
    IO.println s!"COMPLETE ORIGINAL PROPOSITION {orig.type}"
    IO.println s!"CHECKED TYPE {type}"
    IO.println s!"ORIGINAL MODULE CONSTANT COUNT {officialData.constants.size}"
    return 0
