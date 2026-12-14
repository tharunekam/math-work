import Lean.Data.Json
import lemmas.E1052SessionA4gm.PackedAdvance

/-!
# Untrusted full-field checkpoint generation for original packet row 702

This executable generates witnesses only. Its native execution is not a
proof, accepted computation, or substitute for the original Boolean test.
Every emitted segment still needs an exact kernel-checked endpoint equality.
The immutable original table supplies row403/base13697 and the unchanged cell.
Configuration, packet and price cache are prepared once; each step calls the
exact `E1052SessionA4gm.packedAdvance` without changing the action or children.

Generator: sess-20261214-0603-a4gm. All inherited mathematics, certificates and
evaluator authorship remain unchanged.
-/

namespace E1052SessionA4gm.Row702.Generation

open Lean WitegForest H3ResidualF2f3

def checkpointName (n : Nat) : String :=
  "c" ++ (if n < 10 then "00" else if n < 100 then "0" else "") ++ toString n

def renderNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

def renderChild : Option State → String
  | none => "none"
  | some s =>
      "some ⟨" ++ toString s.lower ++ ", " ++ renderNatList s.tags ++ ", ⟨" ++
        toString s.ratio.num ++ ", " ++ toString s.ratio.den ++ "⟩⟩"

def renderItem (item : Item) : String :=
  "(" ++ toString item.1 ++ ", " ++ renderChild item.2 ++ ")"

def renderCursor (cursor : Cursor) : String :=
  "([" ++ String.intercalate ", " (cursor.1.map renderItem) ++ "], " ++
    toString cursor.2 ++ ")"

def packedInstructionCount : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, word =>
      if word = 0 then 0 else 1 + packedInstructionCount fuel (tail word)

def remainingInstructions (word : Nat) : Nat :=
  packedInstructionCount (word.log2 + 1) word

def cursorMetadata (n previousFuel cumulativeFuel : Nat) (cursor : Cursor) : Json :=
  Json.mkObj [
    ("name", toJson (checkpointName n)),
    ("index", toJson n),
    ("fuel_from_previous", toJson previousFuel),
    ("cumulative_fuel_budget", toJson cumulativeFuel),
    ("pending_count", toJson cursor.1.length),
    ("word_decimal", toJson (toString cursor.2)),
    ("word_bits", toJson (if cursor.2 = 0 then 0 else cursor.2.log2 + 1)),
    ("remaining_packed_instructions", toJson (remainingInstructions cursor.2))]

def emitCursor (output : IO.FS.Handle) (n : Nat) (cursor : Cursor) : IO Unit :=
  do
    output.putStrLn ("def " ++ checkpointName n ++ " : H3ResidualF2f3.Cursor := " ++
      renderCursor cursor ++ "\n")
    output.flush

/-- Native witness production only; all returned fields require later checking. -/
def generate (c : Config) (price : Nat → Fraction) (output : IO.FS.Handle) :
    Nat → Nat → Nat → Cursor → Array Json → IO (Array Json × Nat)
  | 0, _, _, _, _ =>
      throw (IO.userError "Witness generation exhausted its fixed segment budget")
  | budget + 1, index, cumulativeFuel, cursor, metadata => do
      if cursor.1.isEmpty then
        unless cursor.2 == 0 do
          throw (IO.userError "Empty pending list retained a nonzero compressed word")
        return (metadata, cumulativeFuel)
      let remaining := remainingInstructions cursor.2
      let fuel := if remaining == 0 then 1 else min 32 remaining
      match packedAdvance WitegSingleExceptions.filter price c fuel cursor.1 cursor.2 with
      | none =>
          throw (IO.userError s!"Original packed advance failed at checkpoint {index}")
      | some finish =>
          let nextIndex := index + 1
          let nextFuel := cumulativeFuel + fuel
          emitCursor output nextIndex finish
          IO.println s!"Emitted {checkpointName nextIndex}: {fuel} fuel, {finish.1.length} pending items."
          (← IO.getStdout).flush
          let nextMetadata := metadata.push (cursorMetadata nextIndex fuel nextFuel finish)
          generate c price output budget nextIndex nextFuel finish nextMetadata

def run (leanOutput jsonOutput : System.FilePath) : IO Unit := do
  IO.println "Starting untrusted row702 witness generation; no proof acceptance."
  (← IO.getStdout).flush
  unless WitegRejectedCover.ordinaryRows[403]? == some 13697 do
    throw (IO.userError "Original row403 does not identify base13697")
  let some originalCell := WitegNumericInstructions.ordinaryCells[403]?
    | throw (IO.userError "Original certificate index403 is absent")
  let cut := 2 ^ (originalCell % 128)
  let initial : Cursor :=
    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)], originalCell >>> 7)
  unless originalCell == 0x3ed6c0075d1da06fda3adebdaffabbd41efbed77aa3affab6f7f7fbfdbea00fbfea00edefa8fbeaeb6800f41e8deaf5ff6add7fd5f5affffaf56eaf5ed00001bd7dbabb5b5b1debeef683ed76b7d75d63b6eadd75ddaebd6faf5ef55f7d41feffaebaed751babaf76ffb5ed75ddbdebdeedff6fb1daf5d7af5ebd6ebd7beef7d5d476b1e8fb5ff6dd5f56ed31 do
    throw (IO.userError "Original row702 certificate differs from the immutable source")
  unless originalCell % 128 == 49 do
    throw (IO.userError "Original row702 cutoff exponent is not49")
  unless remainingInstructions initial.2 == 786 do
    throw (IO.userError "Original row702 encoded instruction count is not786")
  let output ← IO.FS.Handle.mk leanOutput IO.FS.Mode.write
  output.putStrLn "import lemmas.E1052SessionA4gm.PackedAdvance\n"
  output.putStrLn "/-! Untrusted native checkpoint witnesses. No acceptance theorem is asserted. -/\n"
  output.putStrLn "namespace E1052SessionA4gm.Row702.Checkpoints\n"
  emitCursor output 0 initial
  IO.println "Emitted initial cursor; preparing original configuration, packet and price cache."
  (← IO.getStdout).flush
  let (metadata, totalFuel) ←
    WitegDyadicDirective.forceConfig (makeConfig 13697 53 .ordinary) fun c =>
      WitegDyadicDirective.forcePacket (WitegDyadicFast.fastTable 13697 53 cut) fun p =>
        WitegPriceCache.withTable (WitegRawTerminals.valueAt c.tailCap p)
          11 (53 + 2 - 11) fun price => do
            unless c.valid && decide (0 < 13697 ∧ 4 < cut ∧ 0 < c.tailCap.den) do
              throw (IO.userError "Original configuration side conditions failed natively")
            generate c price output 128 0 0 initial #[cursorMetadata 0 0 0 initial]
  output.putStrLn "end E1052SessionA4gm.Row702.Checkpoints"
  output.flush
  let report := Json.mkObj [
    ("status", toJson "UNTRUSTED_WITNESSES_ONLY"),
    ("session_id", toJson "sess-20261214-0603-a4gm"),
    ("original_source_commit", toJson "61fa3e91347285df3e135ed9ecc204f34b9a0f56"),
    ("packet_index", toJson (702 : Nat)),
    ("original_table_index", toJson (403 : Nat)),
    ("base", toJson (13697 : Nat)),
    ("mode", toJson "ordinary"),
    ("cell_decimal", toJson (toString originalCell)),
    ("cut_exponent", toJson (originalCell % 128)),
    ("cut_decimal", toJson (toString cut)),
    ("initial_packed_instructions", toJson (remainingInstructions initial.2)),
    ("chunk_fuel_cap", toJson (32 : Nat)),
    ("segment_budget", toJson (128 : Nat)),
    ("segments", toJson (metadata.size - 1)),
    ("total_fuel_budget", toJson totalFuel),
    ("checkpoints", Json.arr metadata)]
  IO.FS.writeFile jsonOutput (report.pretty ++ "\n")
  IO.println s!"Generated {metadata.size} untrusted full-field cursors; total fuel budget {totalFuel}."

end E1052SessionA4gm.Row702.Generation

def main (args : List String) : IO Unit :=
  match args with
  | [leanOutput, jsonOutput] =>
      E1052SessionA4gm.Row702.Generation.run leanOutput jsonOutput
  | _ => throw (IO.userError "Usage: GenerateRow702.lean CHECKPOINTS.lean checkpoints.json")
