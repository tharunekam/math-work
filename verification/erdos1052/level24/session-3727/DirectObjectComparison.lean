import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

open Lean

abbrev Decls := Std.HashMap Name ConstantInfo

/-- Use the most private genuine artifact, including proof bodies, as in LeanChecker. -/
unsafe def readDecls (file : System.FilePath) : IO (ModuleData × Decls) := do
  let mut files := #[file]
  let server := OLeanLevel.server.adjustFileName file
  if ← server.pathExists then
    files := files.push server
    let priv := OLeanLevel.private.adjustFileName file
    if ← priv.pathExists then files := files.push priv
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw <| IO.userError "empty original module"
  let some (first, _) := parts[0]? | throw <| IO.userError "missing exported module part"
  let mut decls : Decls := {}
  for n in data.constNames, ci in data.constants do
    unless n == ci.name do throw <| IO.userError s!"misnamed constant: {n}"
    decls := decls.insert n ci
  return (first, decls)

/-- Find the transitive references to authentic FC and R1 constants from all target proof objects. -/
partial def originalClosure (originals : Decls) (todo : List Name) (seen : Decls := {}) : Decls :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then originalClosure originals rest seen
    else if let some ci := originals[n]? then
      originalClosure originals (ci.getUsedConstantsAsSet.toList ++ rest) (seen.insert n ci)
    else originalClosure originals rest seen


unsafe def main (args : List String) : IO Unit := do
  let [fullFC, fullR1, slicedFC, slicedR1, application] := args | throw <| IO.userError "expected five original/constructed objects"
  let (_, fc) ← readDecls fullFC
  let (_, r1) ← readDecls fullR1
  let (_, fc2) ← readDecls slicedFC
  let (_, r12) ← readDecls slicedR1
  let (_, candidate) ← readDecls application
  let combine (a b : Decls) := b.toList.foldl (fun acc (n,c) => acc.insert n c) a
  let original := combine fc r1
  let aligned := combine fc2 r12
  let mut names : NameSet := {}
  for (_, ci) in candidate.toList do
    names := ci.getUsedConstantsAsSet.foldl (fun a k => a.insert k) names
  let subset := originalClosure original names.toList
  let expectedDirect := #[`Erdos1052.properUnitaryDivisors, `Erdos1052.IsUnitaryPerfect, `OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul]
  let mut directVerified : NameSet := {}
  let mut direct := 0
  let mut typesEqual := 0
  let mut definitionBodies := 0
  let mut mismatch := 0
  for (n, ci) in subset.toList do
    let wanted := names.contains n
    if wanted then
      direct := direct+1
      unless expectedDirect.contains n do throw <| IO.userError s!"unexpected direct dependency: {n}"
    let some other := aligned[n]? | IO.println s!"missing from construction: {n}, direct:{wanted}"; mismatch := mismatch+1; continue
    let typeOK := ci.levelParams == other.levelParams && ci.type == other.type
    if typeOK then typesEqual := typesEqual+1 else mismatch := mismatch+1
    match ci, other with
    | .defnInfo a, .defnInfo b =>
      let valueOK := a.value == b.value
      if valueOK then definitionBodies := definitionBodies+1 else mismatch := mismatch+1
      if wanted && typeOK && valueOK then directVerified := directVerified.insert n
      IO.println s!"defined {n} direct:{wanted} type:{typeOK} body:{valueOK}"
    | .thmInfo a, .thmInfo b =>
      if wanted && typeOK && a.value == b.value then directVerified := directVerified.insert n
      IO.println s!"theorem {n} direct:{wanted} type:{typeOK} identicalProof:{a.value == b.value}"
    | .opaqueInfo a, .opaqueInfo b =>
      let valueOK := a.value == b.value
      if valueOK then definitionBodies := definitionBodies+1 else mismatch := mismatch+1
      IO.println s!"opaque {n} direct:{wanted} type:{typeOK} body:{valueOK}"
    | _, _ => throw <| IO.userError s!"unexpected canonical declaration category: {n}"
  IO.println s!"comparison summary: selected={subset.size} direct={direct} typesEqual={typesEqual} definitionBodiesEqual={definitionBodies} mismatch={mismatch}"
  unless direct == expectedDirect.size && expectedDirect.all directVerified.contains do
    throw <| IO.userError "a direct original constant, type or value failed the structural comparison"
  IO.println "all direct original kernel constants, universe parameters, types, definitions and proof bodies are structurally identical"
