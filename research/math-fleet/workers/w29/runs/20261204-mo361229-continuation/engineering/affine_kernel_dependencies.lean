
open Lean Elab Command in
run_cmd do
  -- The checker has just elaborated this module's original declarations. Use
  -- its private kernel environment before serializing proofs as imported data.
  let env := (← getEnv).setExporting false
  let kernel := env.checked.get
  let entries := kernel.constants.foldStage2 (fun acc n ci => acc.push (n, ci)) #[]
  let mut rows : Array Json := #[]
  for (n, ci) in entries do
    let deps := ci.getUsedConstantsAsSet.toArray.qsort Name.lt
    let relevant := deps.filter fun d => match env.getModuleIdxFor? d with
      | none => true
      | some idx => (env.allImportedModuleNames[idx.toNat]!).toString.startsWith "W29"
    let loc ← findDeclarationRanges? n
    let positions := loc.map fun r => #[r.range.pos.line, r.range.pos.column,
        r.range.endPos.line, r.range.endPos.column,
        r.selectionRange.pos.line, r.selectionRange.pos.column]
    rows := rows.push <| Json.mkObj [
      ("name", toJson n.toString), ("source", toJson positions),
      ("dependencies", toJson (relevant.map Name.toString))]
  logInfo <| "W29_DEPENDENCY_GRAPH " ++ (Json.mkObj [
    ("module", toJson env.mainModule.toString), ("rows", toJson rows)]).compress
