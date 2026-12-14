import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor generator for exact original H3 packet row723.
Adapted from the accepted b74a row668 generator and the bounded row678 loop.
Original Witeg/d425/324f/ced9 search and certificates retain their authorship.
Residual composition and cached adapter are by f2f3; segmentation by 7a76.
The b74a generator/emitter method is retained for this session9464 packet.
Frozen original: CellSixHoles7517.lean at
61fa3e91347285df3e135ed9ecc204f34b9a0f56.
The 856 encoded digits are metadata, not a terminal-step assumption.
Session: sess-20261214-0558-9464.
Every emitted transition still requires a separate decide +kernel proof.
-/

namespace E1052Session9464.Row723.SegmentedGenerator

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def packed723 : Nat :=
  0x3debd7d60000000e800ec631ff501bbdf5ef6eeb58fbeaeb63fead7dbd5b6bab7d76f7d503c7ad6d8eaeebb7d7b4060eedafabedd407768eaebb5bd7fd5f57abfffeabb5ddaeda3feffffad1d75b475d5ddaf7dea07e8ebb5ddbdbef51d76800f4775d7df5777ddf5f6edad6d8ebadf7dafbed76edebdebbd7bef7fda7d5b1ebd6dbff55bbaeefdf77fdead1f7fd5e8ddaebd75eb7ddbab5b39

def chunkFuel : Nat := 32
def maxSegments : Nat := 256

def natListJson (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

def stateJson (s : State) : String :=
  "{\"lower\":" ++ toString s.lower ++ ",\"tags\":" ++ natListJson s.tags ++
  ",\"ratio\":[" ++ toString s.ratio.num ++ "," ++ toString s.ratio.den ++ "]}"

def itemJson (x : Item) : String :=
  "[" ++ toString x.1 ++ "," ++
  (match x.2 with | none => "null" | some s => stateJson s) ++ "]"

def cursorJson (c : Cursor) : String :=
  "[[" ++ String.intercalate "," (c.1.map itemJson) ++ "]," ++ toString c.2 ++ "]"

def generate : IO Unit := do
  let initial : Cursor :=
    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],
      WitegNumericInstructions.expand (packed723 >>> 7))
  let cut := 2 ^ (packed723 % 128)
  let mut remainingCode := initial.2
  let mut encodedDigits := 0
  while remainingCode != 0 do
    encodedDigits := encodedDigits + 1
    remainingCode := remainingCode / 9
  if encodedDigits != 856 then
    throw <| IO.userError ("Unexpected encoded digit count: " ++ toString encodedDigits)
  let mut cursors := [initial]
  let mut current := initial
  let mut segments := 0
  let mut finished := false
  for chunk in List.range maxSegments do
    if !finished then
      match cachedAdvance WitegSingleExceptions.filter 7517 53 .sixHoles
          cut chunkFuel current.1 current.2 with
      | none =>
          throw <| IO.userError ("Original segment failed: " ++ toString chunk)
      | some next =>
          current := next
          cursors := cursors ++ [next]
          segments := segments + 1
          if next.1.isEmpty then
            unless next.2 == 0 do
              throw <| IO.userError "Empty pending work has nonzero remaining code"
            finished := true
          IO.println ("Generated cursor " ++ toString segments ++
            "; pending=" ++ toString next.1.length)
  unless finished && current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Fixed segment bound reached before exact ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0558-9464\",\"row\":723," ++
    "\"w\":7517,\"e\":53,\"mode\":\"sixHoles\",\"position\":24," ++
    "\"packed\":" ++ toString packed723 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString encodedDigits ++
    ",\"encoded_digits\":" ++ toString encodedDigits ++
    ",\"chunk_fuel\":" ++ toString chunkFuel ++
    ",\"max_segments\":" ++ toString maxSegments ++
    ",\"segments\":" ++ toString segments ++
    ",\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row723-cursors.json" data
  IO.println "Wrote row723-cursors.json; all cursors remain untrusted witness data."

end E1052Session9464.Row723.SegmentedGenerator

def main : IO Unit := E1052Session9464.Row723.SegmentedGenerator.generate
