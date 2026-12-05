import Lean
import Lean.DeclarationRange
import Lean.Util.FoldConsts
import EuclideanMidpointRigidity.Rigidity
import JonesConclusion

/-! Offline dependency audit only. This tool is never part of a submission.
For each reachable research declaration, inspect the kernel type and body.
Report imports, including dependencies through private theorem proofs. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut pending : Array Name := #[`MidpointCatalogBridge.exact_rigidity]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.allImportedModuleNames[i.toNat]!
    let m := mod.toString
    if !(m.startsWith "EuclideanMidpointRigidity." ||
        ["BridgeCore","JonesAdapter","JonesConclusion"].contains m) then continue
    let some info := env.checked.get.find? n | throwError "Missing kernel declaration: {n}"
    let deps := info.getUsedConstantsAsSet.toList
    for dep in deps do pending := pending.push dep
    let ranges ← findDeclarationRanges? n
    let range := ranges.map fun r => (r.range.pos, r.range.endPos)
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | _ => "other"
    let entry := Json.mkObj [("name", toJson n.toString), ("module",toJson m),
      ("range",toJson range), ("kind",toJson kind),
      ("dependencies",toJson (deps.map (·.toString)))]
    liftIO <| IO.println ("W100DECL " ++ entry.compress)
  for (n,_) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.allImportedModuleNames[i.toNat]!
    if !mod.toString.startsWith "EuclideanMidpointRigidity." then continue
    let some ranges ← findDeclarationRanges? n | continue
    let entry := Json.mkObj [("name",toJson n.toString),("module",toJson mod.toString),
      ("range",toJson (ranges.range.pos,ranges.range.endPos)),("reachable",toJson (seen.contains n))]
    liftIO <| IO.println ("W100RANGE " ++ entry.compress)
