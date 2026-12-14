import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor data generator for original E1052 H3 packet row 765.
Session: sess-20261214-0607-026b.
Claim: 51dc663efd59a08283aa81890889fff1f8e10d61.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary5749.lean.
Original search/certificate credits and f2f3 residual interfaces are unchanged.
The full-cursor generation pattern and serializers are from released row607
by sess-20261214-0603-7a76. The bounded dynamic loop follows released
row718 by sess-20261214-0410-df99. Generated values are not proof evidence.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed765 : Nat :=
  0x3ded7dac01f6badb8debab6307d5b775fb6baf7d680eb68df5747001da0e03ac6edff6ad0efdbfef41dadbaffb57d77d6dff68f46df77efa000f5b75b7d747fd7af7eedff7affb5f6f5f77afbbdddbfedf63fedaefbbdf56800df6baed7db7ed7ebf6dd5a3bb5d1f6f6a03b47b5feffab680038363b76fac63bfd5d6d6fab7a375daea0f46fab71d6eda00f5dadd6ea3d763dfb775b60eebfedf6ddf5fd401dea0fabbafbafb41f5aed7addafd5bdefabad075d756c001f56eed13ae8f6fa80ddddfafed7abdafbeed2a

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

def recordJson (cut actions : Nat) (cursors : List Cursor) (finished : Bool) : String :=
  "{\"schema_version\":1,\"session_id\":\"sess-20261214-0607-026b\"," ++
  "\"row\":765,\"w\":5749,\"e\":53,\"mode\":\"ordinary\",\"position\":96," ++
  "\"packed\":" ++ toString packed765 ++ ",\"cutoff\":" ++ toString cut ++
  ",\"encoded_actions\":" ++ toString actions ++ ",\"chunk_fuel\":32,\"max_segments\":64," ++
  "\"segments\":" ++ toString (cursors.length - 1) ++ ",\"fully_terminated\":" ++
  (if finished then "true" else "false") ++ ",\"cursors\":[" ++
  String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"

def main : IO Unit := do
  let initial : Cursor :=
    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],
      WitegNumericInstructions.expand (packed765 >>> 7))
  let cut := 2 ^ (packed765 % 128)
  if cut != 4398046511104 then
    throw <| IO.userError "Unexpected original cutoff"
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 1120 then
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  let mut chunks := 0
  IO.FS.writeFile "row765-cursors.partial.json" (recordJson cut actionCount cursors false)
  while !current.1.isEmpty do
    if chunks >= 64 then
      throw <| IO.userError "Generation exceeded 64 full-cursor segments"
    match cachedAdvance WitegSingleExceptions.filter 5749 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Original segment failed: " ++ toString chunks)
    | some next =>
      current := next
      cursors := cursors ++ [next]
      chunks := chunks + 1
      IO.println ("Generated full cursor " ++ toString chunks ++
        "; pending=" ++ toString next.1.length ++
        "; code_zero=" ++ toString (next.2 == 0))
      IO.FS.writeFile "row765-cursors.partial.json" (recordJson cut actionCount cursors false)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Bound reached without the exact terminal cursor ([], 0)"
  if chunks == 0 then
    throw <| IO.userError "Unexpected empty computation"
  IO.FS.writeFile "row765-cursors.json" (recordJson cut actionCount cursors true)
  IO.println ("Wrote row765-cursors.json with " ++ toString chunks ++
    " full-cursor segments. Generated values remain untrusted.")
