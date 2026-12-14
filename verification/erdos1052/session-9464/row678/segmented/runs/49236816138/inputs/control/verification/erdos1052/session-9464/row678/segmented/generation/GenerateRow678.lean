import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor generator for exact original H3 packet row678.
Adapted from the accepted row607 generator by session7a76.
Original verifier and residual adapter retain all inherited authorship.
Session: sess-20261214-0558-9464.
Every emitted transition still requires a separate decide +kernel proof.
-/

namespace E1052Session9464.Row678.SegmentedGenerator

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def packed678 : Nat :=
  0x1dae03eb1d75ba03bd7df6a13ad75ed1d75f5bdbebabed75bdf5d5bafeab18e3aeada75dfbdbdef5ffff501baf77eb751d77ef7add7bd6d6fef68000ffa8edadf575d776bebbebebaf5689cff5d4060fb5d6ded5ebab6ffabebdf5a00f76bbdaf7aeae8eb68dff7fffaf5776fbedebbbddef7d5ff6a3ae8ed7db6bef56ed39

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
      WitegNumericInstructions.expand (packed678 >>> 7))
  let cut := 2 ^ (packed678 % 128)
  let mut remainingCode := initial.2
  let mut encodedDigits := 0
  while remainingCode != 0 do
    encodedDigits := encodedDigits + 1
    remainingCode := remainingCode / 9
  let mut cursors := [initial]
  let mut current := initial
  let mut segments := 0
  let mut finished := false
  for chunk in List.range maxSegments do
    if !finished then
      match cachedAdvance WitegSingleExceptions.filter 3593 53 .sixHoles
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
  let data := "{\"session_id\":\"sess-20261214-0558-9464\",\"row\":678," ++
    "\"w\":3593,\"e\":53,\"mode\":\"sixHoles\",\"position\":8," ++
    "\"packed\":" ++ toString packed678 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"encoded_digits\":" ++ toString encodedDigits ++
    ",\"chunk_fuel\":" ++ toString chunkFuel ++
    ",\"max_segments\":" ++ toString maxSegments ++
    ",\"segments\":" ++ toString segments ++
    ",\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row678-cursors.json" data
  IO.println "Wrote row678-cursors.json; all cursors remain untrusted witness data."

end E1052Session9464.Row678.SegmentedGenerator

def main : IO Unit := E1052Session9464.Row678.SegmentedGenerator.generate
