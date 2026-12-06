import Lean.Environment

open Lean

private def checkedTheoremType (data : ModuleData) : IO Expr := do
  let some c := data.constants.find? (fun c => c.name == `W402.Final.bounded_two_defects)
    | throw <| IO.userError "original checked theorem missing from W402Final.olean"
  let .thmInfo info := c
    | throw <| IO.userError "original declaration is not a theorem"
  unless info.levelParams.isEmpty do
    throw <| IO.userError "unexpected universe parameter in the graph theorem"
  return info.type

private def registeredBody (data : ModuleData) : IO Expr := do
  let some c := data.constants.find? (fun c => c.name == `OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1)
    | throw <| IO.userError "registered graph proposition missing from the canonical module"
  let .defnInfo info := c
    | throw <| IO.userError "the registered proposition is not a definition"
  unless info.levelParams.isEmpty && info.type.isProp do
    throw <| IO.userError "unexpected universe or result type in the registered graph proposition"
  return info.value

def main : List String → IO Unit
  | [checkedFile, canonicalFile] => do
    let original ← readModuleData (System.FilePath.mk checkedFile)
    let canonical ← readModuleData (System.FilePath.mk canonicalFile)
    let originalType ← checkedTheoremType original.1
    let canonicalValue ← registeredBody canonical.1
    unless originalType == canonicalValue do
      throw <| IO.userError "the original theorem type and canonical definition are not alpha-equivalent"
    IO.println s!"W402_REGISTERED_EXPRESSION alpha_equivalent=true binder_sensitive_equal={Expr.equal originalType canonicalValue} theorem_hash={originalType.hash} canonical_hash={canonicalValue.hash}"
  | _ => throw <| IO.userError "pass the original theorem object and the canonical module object"
