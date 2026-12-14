import Lean
import H3GlueTypeGuardB3e8

/-!
Optional research tooling, never a submission. Read the actual checked environment
after successful conditional glue verification. No source is pruned by this audit.
-/

open Lean Elab Command

namespace E1052H3B3e8.DependencyAudit

def directDependencies (info : ConstantInfo) : Array Name := Id.run do
  let mut out := info.type.getUsedConstants
  if let some value := info.value? (allowOpaque := true) then
    out := out ++ value.getUsedConstants
  if let .inductInfo value := info then
    out := out ++ value.ctors.toArray
  return out

partial def closure (env : Environment) (pending : List Name)
    (seen : NameSet := {}) (missing : NameSet := {}) : NameSet × NameSet :=
  match pending with
  | [] => (seen, missing)
  | name :: rest =>
    if seen.contains name then closure env rest seen missing
    else
      let seen := seen.insert name
      match env.checked.get.find? name with
      | none => closure env rest seen (missing.insert name)
      | some info => closure env ((directDependencies info).toList ++ rest) seen missing

def nameArray (names : NameSet) : Array Name := names.toArray.qsort Name.lt

def nameJson (names : Array Name) : Json := toJson (names.map Name.toString)

def roots : Array Name := #[
  `WitegRejectedCover.registered_of_rows,
  `WitegNumericInstructions.single,
  `WitegNumericInstructions.verify,
  `WitegNumericInstructions.finish,
  `WitegRejectedCover.assemble,
  `WitegRejectedCover.RowsClosed,
  `E1052H3B3e8.IndexedRows.rowsClosed_of_semantic_blocks,
  `E1052H3B3e8.GlueTypeGuard.registered_of_semantic_blocks]

def relevant (name : Name) : Bool :=
  let text := name.toString
  text.startsWith "Witeg" || text.startsWith "E1052H3B3e8" ||
    text.startsWith "_private.PureNumericDefault." ||
    text.startsWith "_private.H3SemanticTailB3e8." ||
    text.startsWith "_private.IndexedRowsB3e8."

elab "#h3_dependency_audit" : command => do
  let env ← getEnv
  let mut reports : Array Json := #[]
  let mut union : NameSet := {}
  let mut absent : NameSet := {}
  for root in roots do
    let (used, missing) := closure env [root]
    let names := nameArray used
    reports := reports.push (Json.mkObj [
      ("root", toJson root.toString),
      ("reachable_constants", nameJson names),
      ("relevant_constants", nameJson (names.filter relevant)),
      ("missing_constants", nameJson (nameArray missing))])
    for name in names do union := union.insert name
    for name in nameArray missing do absent := absent.insert name
  let mut edges : Array Json := #[]
  for name in (nameArray union).filter relevant do
    if let some info := env.checked.get.find? name then
      edges := edges.push (Json.mkObj [
        ("name", toJson name.toString),
        ("direct_dependencies", nameJson ((directDependencies info).qsort Name.lt)),
        ("has_body", toJson (info.hasValue (allowOpaque := true)))])
  let document := Json.mkObj [
    ("scope", toJson "checked-environment transitive constant references; no source pruning"),
    ("roots", Json.arr reports),
    ("relevant_direct_edges", Json.arr edges),
    ("missing_constants", nameJson (nameArray absent))]
  let output ← liftIO (IO.getEnv "H3_DEPENDENCY_OUTPUT")
  match output with
  | none => throwError "H3_DEPENDENCY_OUTPUT is not set"
  | some path => liftIO (IO.FS.writeFile path (document.pretty ++ "\n"))

#h3_dependency_audit

end E1052H3B3e8.DependencyAudit
