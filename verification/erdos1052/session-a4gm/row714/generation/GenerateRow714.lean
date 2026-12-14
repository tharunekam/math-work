import Lean.Data.Json
import lemmas.E1052SessionA4gm.PackedAdvance

/-!
# Untrusted full-field checkpoint generation for original packet row 714

This executable generates witnesses only. Its native execution is not a
proof, accepted computation, or substitute for the original Boolean test.
Every emitted segment still needs an exact kernel-checked endpoint equality.
The immutable original table supplies row227/base9277 and the unchanged cell.
Configuration, packet and price cache are prepared once; each step calls the
exact `E1052SessionA4gm.packedAdvance` without changing the action or children.

Generator: sess-20261214-0603-a4gm. All inherited mathematics, certificates and
evaluator authorship remain unchanged.
-/

namespace E1052SessionA4gm.Row714.Generation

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
  IO.println "Starting untrusted row714 witness generation; no proof acceptance."
  (← IO.getStdout).flush
  unless WitegRejectedCover.ordinaryRows[227]? == some 9277 do
    throw (IO.userError "Original row227 does not identify base9277")
  let some originalCell := WitegNumericInstructions.ordinaryCells[227]?
    | throw (IO.userError "Original certificate index227 is absent")
  let cut := 2 ^ (originalCell % 128)
  let initial : Cursor :=
    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)], originalCell >>> 7)
  unless originalCell == 0x1e00ffab5df5c7bdf7ed1db5afbd7d68ed6baeb7dafb74007daebadd6df51bab7d75d6bd756b7d5da00da75a36d75dbb6b75001d60eb6df406fafb56eadf57db40001027809cff7fffd4013c001ebb5be8f5beb8ed6ef137effafd7f1d75ebdff7fdff6aeb00741b475d835a3aec75dbb75dfffeeffff7fffd56fa8fabeaeedf77aeef77bdf568ead7ffabab7475f6dad7d5f6d30 do
    throw (IO.userError "Original row714 certificate differs from the immutable source")
  unless originalCell % 128 == 48 do
    throw (IO.userError "Original row714 cutoff exponent is not48")
  unless remainingInstructions initial.2 == 823 do
    throw (IO.userError "Original row714 encoded instruction count is not823")
  let output ← IO.FS.Handle.mk leanOutput IO.FS.Mode.write
  output.putStrLn "import lemmas.E1052SessionA4gm.PackedAdvance\n"
  output.putStrLn "/-! Untrusted native checkpoint witnesses. No acceptance theorem is asserted. -/\n"
  output.putStrLn "namespace E1052SessionA4gm.Row714.Checkpoints\n"
  emitCursor output 0 initial
  IO.println "Emitted initial cursor; preparing original configuration, packet and price cache."
  (← IO.getStdout).flush
  let (metadata, totalFuel) ←
    WitegDyadicDirective.forceConfig (makeConfig 9277 53 .ordinary) fun c =>
      WitegDyadicDirective.forcePacket (WitegDyadicFast.fastTable 9277 53 cut) fun p =>
        WitegPriceCache.withTable (WitegRawTerminals.valueAt c.tailCap p)
          11 (53 + 2 - 11) fun price => do
            unless c.valid && decide (0 < 9277 ∧ 4 < cut ∧ 0 < c.tailCap.den) do
              throw (IO.userError "Original configuration side conditions failed natively")
            generate c price output 128 0 0 initial #[cursorMetadata 0 0 0 initial]
  output.putStrLn "end E1052SessionA4gm.Row714.Checkpoints"
  output.flush
  let report := Json.mkObj [
    ("status", toJson "UNTRUSTED_WITNESSES_ONLY"),
    ("session_id", toJson "sess-20261214-0603-a4gm"),
    ("original_source_commit", toJson "61fa3e91347285df3e135ed9ecc204f34b9a0f56"),
    ("packet_index", toJson (714 : Nat)),
    ("original_table_index", toJson (227 : Nat)),
    ("base", toJson (9277 : Nat)),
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

end E1052SessionA4gm.Row714.Generation

def main (args : List String) : IO Unit :=
  match args with
  | [leanOutput, jsonOutput] =>
      E1052SessionA4gm.Row714.Generation.run leanOutput jsonOutput
  | _ => throw (IO.userError "Usage: GenerateRow714.lean CHECKPOINTS.lean checkpoints.json")
