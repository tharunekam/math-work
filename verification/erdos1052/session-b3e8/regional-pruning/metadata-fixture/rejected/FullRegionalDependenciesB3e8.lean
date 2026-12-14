import Lean
import all Region10321ContractB3e8

/-!
Source-only research tooling, sess-20261214-0606-b3e8. Never a submission.
The guard module placeholder must be replaced from the frozen unpruned leaf
manifest. This collector has not been compiled or executed. It must run only
after the exact imported leaf and guard passed their real proof gates.

No namespace filter is applied to traversal or edge export. Defining-module
selection is used only to enumerate ALL constants originating in the two source
modules; those constants become additional collection seeds. Kernel references
and source mutual-block references are exported separately.
-/

open Lean Elab Command

namespace E1052SessionB3e8.FullRegionalDependencies

def uniqueNames (items : Array Name) : Array Name := Id.run do
  let mut names : NameSet := {}
  for item in items do
    names := names.insert item
  return names.toArray.qsort Name.lt

structure References where
  typeRefs : Array Name := #[]
  valueRefs : Array Name := #[]
  structuralRefs : Array Name := #[]
  sourceGroups : Array Name := #[]

def references (info : ConstantInfo) : References := Id.run do
  let typeRefs := uniqueNames info.type.getUsedConstants
  let valueRefs := uniqueNames <|
    match info.value? (allowOpaque := true) with
    | none => #[]
    | some value => value.getUsedConstants
  let mut structuralRefs : Array Name := #[]
  let mut sourceGroups : Array Name := #[]
  match info with
  | .inductInfo value =>
    structuralRefs := value.all.toArray ++ value.ctors.toArray
  | .ctorInfo value =>
    structuralRefs := #[value.induct]
  | .recInfo value =>
    structuralRefs := value.all.toArray
    for rule in value.rules do
      structuralRefs := structuralRefs.push rule.ctor
      structuralRefs := structuralRefs ++ rule.rhs.getUsedConstants
  | .defnInfo value => sourceGroups := value.all.toArray
  | .thmInfo value => sourceGroups := value.all.toArray
  | .opaqueInfo value => sourceGroups := value.all.toArray
  | _ => pure ()
  return { typeRefs, valueRefs,
    structuralRefs := uniqueNames structuralRefs,
    sourceGroups := uniqueNames sourceGroups }

def References.kernel (r : References) : Array Name :=
  uniqueNames (r.typeRefs ++ r.valueRefs ++ r.structuralRefs)

def References.withSourceGroups (r : References) : Array Name :=
  uniqueNames (r.kernel ++ r.sourceGroups)

partial def closure (env : Kernel.Environment) (pending : List Name)
    (includeSourceGroups : Bool)
    (seen : NameSet := {}) (missing : NameSet := {}) : NameSet × NameSet :=
  match pending with
  | [] => (seen, missing)
  | name :: rest =>
    if seen.contains name then closure env rest includeSourceGroups seen missing
    else
      let seen := seen.insert name
      match env.find? name with
      | none => closure env rest includeSourceGroups seen (missing.insert name)
      | some info =>
        let refs := references info
        let next := if includeSourceGroups then refs.withSourceGroups else refs.kernel
        closure env (next.toList ++ rest) includeSourceGroups seen missing

def namesJson (names : Array Name) : Json :=
  toJson (names.map Name.toString)

def sortedNames (names : NameSet) : Array Name :=
  names.toArray.qsort Name.lt

/-- Preserve exact name component kinds in addition to the human-readable name. -/
def nameComponents : Name → Array Json
  | .anonymous => #[]
  | .str parent value =>
    (nameComponents parent).push (Json.mkObj [("str", toJson value)])
  | .num parent value =>
    (nameComponents parent).push (Json.mkObj [("num", toJson value)])

def definingModule? (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  env.header.moduleNames[index]?

def kindName : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def publicationRoots : Array Name := #[
  `E1052SessionB3e8.Region10321.registered,
  `E1052SessionB3e8.Region10321Guard.exact_registered_contract]

def retainedBridgeAndCertificateRoots : Array Name := #[
  `E1052SessionB3e8.RegionBridge.RejectedSearchesIn,
  `E1052SessionB3e8.RegionBridge.rejected_search_at_of_local_rows,
  `E1052SessionB3e8.RegionBridge.rejected_searches_in_of_local_rows,
  `E1052SessionB3e8.RegionBridge.registered_in_of_rejected_searches,
  `E1052SessionB3e8.RegionBridge.registered_in_of_local_rows,
  `WitegRejectedCover.covers,
  `WitegRejectedCover.ordinaryRows,
  `WitegRejectedCover.sixHoleRows,
  `WitegNumericInstructions.expand,
  `WitegNumericInstructions.test,
  `WitegNumericInstructions.single,
  `WitegDyadicSingle.guarded_sound,
  `E1052H3B3e8.NumericPacking.unpack,
  `E1052H3B3e8.NumericPacking.d,
  `E1052SessionB3e8.PackedPath.decode,
  `E1052Session9a73.checkCachedFrontierSegment_preserves_residual,
  `E1052SessionB3e8.Row841Compact.complete_frontier,
  `E1052SessionB3e8.Row841Compact.residual_closed,
  `E1052SessionB3e8.Row841Compact.accepted,
  `E1052SessionB3e8.Row841Compact.closed,
  `E1052SessionB3e8.FilteredRows.AllClosed,
  `E1052SessionB3e8.FilteredRows.allClosed_each,
  `E1052SessionB3e8.FilteredRows.closed_in_of_filter,
  `E1052SessionB3e8.FilteredRows.ordinary_filter_10321,
  `E1052SessionB3e8.FilteredRows.holes_filter_10321,
  `E1052SessionB3e8.FilteredRows.ordinary_at_10321,
  `E1052SessionB3e8.FilteredRows.holes_at_10321]

def sourceModules : Array Name := #[
  `H3Region10321B3e8,
  `Region10321ContractB3e8]

elab "#full_regional_dependency_audit" : command => do
  let env ← getEnv
  let checked := env.checked.get
  if env.header.trustLevel != 0 then
    throwError "full regional dependency audit requires the recorded trust=0 invocation"
  for sourceModule in sourceModules do
    if (env.getModuleIdx? sourceModule).isNone then
      throwError "missing bound source module {sourceModule}"
  let namedRoots := uniqueNames (publicationRoots ++ retainedBridgeAndCertificateRoots)
  let mut sourceNames : Array Name := #[]
  for (name, _) in checked.constants do
    if let some sourceModule := definingModule? env name then
      if sourceModules.contains sourceModule then
        sourceNames := sourceNames.push name
  sourceNames := uniqueNames sourceNames
  if sourceNames.isEmpty then
    throwError "no source-module declarations were found"
  let seeds := uniqueNames (namedRoots ++ sourceNames)
  let (collected, missing) := closure checked seeds.toList true
  let (publicationReachable, publicationMissing) :=
    closure checked publicationRoots.toList false
  let (retainedReachable, retainedMissing) :=
    closure checked namedRoots.toList false
  let mut edges : Array Json := #[]
  let mut seenDisplayNames : Std.HashSet String := {}
  for name in sortedNames collected do
    let displayName := name.toString
    if seenDisplayNames.contains displayName then
      throwError "ambiguous display-name serialization at {displayName}; use component IDs"
    seenDisplayNames := seenDisplayNames.insert displayName
    if let some info := checked.find? name then
      let refs := references info
      let mut sourceRange := Json.null
      if sourceNames.contains name then
        if let some ranges ← findDeclarationRanges? name then
          sourceRange := Json.mkObj [
            ("start", toJson ranges.range.pos),
            ("end", toJson ranges.range.endPos),
            ("start_utf16_column", toJson ranges.range.charUtf16),
            ("end_utf16_column", toJson ranges.range.endCharUtf16)]
      edges := edges.push (Json.mkObj [
        ("name", toJson displayName),
        ("name_components", Json.arr (nameComponents name)),
        ("defining_module", toJson ((definingModule? env name).map Name.toString)),
        ("kind", toJson (kindName info)),
        ("unsafe", toJson info.isUnsafe),
        ("has_value", toJson (info.hasValue (allowOpaque := true))),
        ("type_dependencies", namesJson refs.typeRefs),
        ("value_dependencies", namesJson refs.valueRefs),
        ("kernel_structural_dependencies", namesJson refs.structuralRefs),
        ("source_mutual_group_dependencies", namesJson refs.sourceGroups),
        ("source_range", sourceRange)])
  let absent := uniqueNames (sortedNames missing ++ sortedNames publicationMissing ++ sortedNames retainedMissing)
  let document := Json.mkObj [
    ("schema", toJson "e1052-full-regional-constant-graph-v1"),
    ("collector_status", toJson "ACTUALLY_READ_CHECKED_ENVIRONMENT"),
    ("session_id", toJson "sess-20261214-0606-b3e8"),
    ("trust_level", toJson env.header.trustLevel.toNat),
    ("namespace_filter_applied", toJson false),
    ("all_source_module_declarations_collected", toJson true),
    ("theorem_and_opaque_values_included", toJson true),
    ("recursor_rule_rhs_included", toJson true),
    ("kernel_and_source_group_edges_separate", toJson true),
    ("source_modules", namesJson sourceModules),
    ("source_declarations", namesJson sourceNames),
    ("publication_roots", namesJson publicationRoots),
    ("retained_roots", namesJson namedRoots),
    ("collection_seeds", namesJson seeds),
    ("publication_reachable", namesJson (sortedNames publicationReachable)),
    ("retained_reachable", namesJson (sortedNames retainedReachable)),
    ("collected_constants", namesJson (sortedNames collected)),
    ("constant_count", toJson edges.size),
    ("missing_constants", namesJson absent),
    ("complete", toJson absent.isEmpty),
    ("nodes", Json.arr edges)]
  let output ← liftIO (IO.getEnv "E1052_FULL_REGIONAL_GRAPH_OUTPUT")
  match output with
  | none => throwError "E1052_FULL_REGIONAL_GRAPH_OUTPUT is not set"
  | some path => liftIO (IO.FS.writeFile path (document.compress ++ "\n"))
  unless absent.isEmpty do
    throwError "the full dependency traversal encountered missing declarations"

#full_regional_dependency_audit

end E1052SessionB3e8.FullRegionalDependencies
