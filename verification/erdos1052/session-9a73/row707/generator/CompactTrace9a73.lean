import lemmas.E1052Session9a73.Frontier

/-!
Diagnostic generator for sess-20261214-0600-9a73.

This executable calls the unchanged original action function. Its output is
untrusted search data, not a theorem, and must be checked by full frontier and
original `advance` equalities in Lean. No proof is discharged by this file.
-/

namespace E1052Row707CompactTrace9a73

open WitegForest WitegDirective H3ResidualF2f3 H3SegmentedF2f3

abbrev Path := E1052Session9a73.Path

structure TaggedItem where
  item : Item
  path : Path

structure Progress where
  pending : List TaggedItem
  code : Nat
  consumed : Nat

def tagChildren (depth : Nat) (parent : Path) (opcode first : Nat)
    (xs : List (Option State)) : List TaggedItem :=
  (xs.zipIdx first).map fun (child, i) =>
    ⟨(depth, child), parent ++ [(opcode, i)]⟩

/-- Used only to resume diagnostics. Include every right sibling at every
ancestor, with its own full root-to-item address. -/
def reconstructTagged (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (root : Item) (ancestorPath : Path) : Path → Option (List TaggedItem)
  | [] => some [⟨root, ancestorPath⟩]
  | (opcode, i) :: tail =>
    match root with
    | (0, _) | (_, none) => none
    | (depth + 1, some s) =>
      match WitegPricesRun.action P price c s opcode with
      | .failed | .done => none
      | .next xs =>
        match xs[i]? with
        | none => none
        | some child =>
          (reconstructTagged P price c (depth, child)
            (ancestorPath ++ [(opcode, i)]) tail).map fun below =>
              below ++ tagChildren depth ancestorPath opcode (i + 1) (xs.drop (i + 1))

def resumePending (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (root : Item) : Option Path → Option (List TaggedItem)
  | none => some []
  | some path => reconstructTagged P price c root [] path

/-- Exactly one original action. A frontier item stores the original remaining
depth; children are spliced before the complete old tail, in original order. -/
def step (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (progress : Progress) : Except String Progress :=
  match progress.pending with
  | [] => .ok progress
  | current :: rest =>
    match current.item with
    | (_, none) => .error "original pending frontier contains none"
    | (0, some _) => .error "original pending item exhausted its depth"
    | (depth + 1, some s) =>
      let opcode := progress.code % 9
      let tail := progress.code / 9
      match WitegPricesRun.action P price c s opcode with
      | .failed => .error s!"original action failed: action={progress.consumed}, opcode={opcode}, depth={depth + 1}, lower={s.lower}"
      | .done => .ok ⟨rest, tail, progress.consumed + 1⟩
      | .next xs =>
        .ok ⟨tagChildren depth current.path opcode 0 xs ++ rest,
          tail, progress.consumed + 1⟩

def segment (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) :
    Nat → Progress → Except String Progress
  | 0, progress => .ok progress
  | fuel + 1, progress =>
    if progress.pending.isEmpty then .ok progress
    else (step P price c progress).bind (segment P price c fuel)

def quote (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n") ++ "\""

def jsonPath : Option Path → String
  | none => "null"
  | some path =>
    "[" ++ String.intercalate "," (path.map fun (opcode, i) =>
      "[" ++ toString opcode ++ "," ++ toString i ++ "]") ++ "]"

def headPath (progress : Progress) : Option Path :=
  progress.pending.head?.map TaggedItem.path

def actualFrontier (progress : Progress) : List Item :=
  progress.pending.map TaggedItem.item

def printCheckpoint (stdout : IO.FS.Stream) (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (root : Item)
    (initialCode segmentIndex : Nat) (progress : Progress) : IO Unit := do
  let path := headPath progress
  let rebuilt := E1052Session9a73.frontier P price c root path
  let rebuildEqual := decide (rebuilt = some (actualFrontier progress))
  let quotientEqual := progress.code == initialCode / 9 ^ progress.consumed
  let maxPath := progress.pending.foldl (fun n item => max n item.path.length) 0
  let line := "{\"kind\":\"checkpoint\",\"segment\":" ++ toString segmentIndex ++
    ",\"consumed_actions\":" ++ toString progress.consumed ++
    ",\"code_decimal\":" ++ quote (toString progress.code) ++
    ",\"frontier_path\":" ++ jsonPath path ++
    ",\"pending_count\":" ++ toString progress.pending.length ++
    ",\"max_path_length\":" ++ toString maxPath ++
    ",\"diagnostic_rebuild_equal\":" ++ toString rebuildEqual ++
    ",\"diagnostic_code_quotient_equal\":" ++ toString quotientEqual ++
    ",\"complete\":" ++ toString progress.pending.isEmpty ++ "}"
  stdout.putStrLn line
  stdout.flush
  unless rebuildEqual && quotientEqual do
    throw (IO.userError "diagnostic comparison failed; this trace is not usable")

/-- Trace a bounded number of segments. A later invocation can resume from a
previous checkpoint without replaying the already consumed prefix. -/
def run (cell chunkActions maxSegments startActions : Nat)
    (startPath : Option Path) (startCode : Option Nat) : IO Unit := do
  let stdout ← IO.getStdout
  let w := 14489
  let e := 53
  let cut := 2 ^ (cell % 128)
  let c := makeConfig w e .ordinary
  let packet := WitegDyadicFast.fastTable w e cut
  let rawPrice := WitegRawTerminals.valueAt c.tailCap packet
  let table := WitegPriceCache.build rawPrice 11 (e + 2 - 11)
  let price := WitegPriceCache.read rawPrice table 11
  let root : Item := (55, some ⟨2048, [31, 223, 607], Fraction.one⟩)
  let initialCode := WitegNumericInstructions.expand (cell >>> 7)
  let pending ← match resumePending WitegSingleExceptions.filter price c root startPath with
    | some items => pure items
    | none => throw (IO.userError "compact resume path does not reconstruct a frontier")
  let code := startCode.getD initialCode
  let mut progress : Progress := ⟨pending, code, startActions⟩
  stdout.putStrLn ("{\"kind\":\"header\",\"schema\":\"e1052.compact.trace.v1\"," ++
    "\"untrusted_diagnostic\":true,\"packet_index\":707,\"mode\":\"ordinary\"," ++
    "\"base\":14489,\"original_index\":431,\"chunk_actions\":" ++ toString chunkActions ++
    ",\"start_actions\":" ++ toString startActions ++ "}")
  stdout.flush
  printCheckpoint stdout WitegSingleExceptions.filter price c root initialCode 0 progress
  for i in List.range maxSegments do
    unless progress.pending.isEmpty do
      progress ← match segment WitegSingleExceptions.filter price c chunkActions progress with
        | .ok next => pure next
        | .error message => throw (IO.userError message)
      printCheckpoint stdout WitegSingleExceptions.filter price c root initialCode (i + 1) progress
  if progress.pending.isEmpty then
    unless progress.code == 0 do
      throw (IO.userError "frontier is empty but original expanded code is nonzero")
    stdout.putStrLn ("{\"kind\":\"terminal\",\"consumed_actions\":" ++
      toString progress.consumed ++ ",\"remaining_code\":0,\"proof_status\":\"untrusted\"}")
  else
    stdout.putStrLn ("{\"kind\":\"paused\",\"consumed_actions\":" ++
      toString progress.consumed ++ ",\"proof_status\":\"untrusted\"}")
  stdout.flush

end E1052Row707CompactTrace9a73
