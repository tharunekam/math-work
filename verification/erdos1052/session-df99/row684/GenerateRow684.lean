import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor data generator for original E1052 H3 packet row 684.
Session: sess-20261214-0410-df99.
Claim: 323d7330fef3c95de459243d7b003fa5d3b3c750.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary4273.lean.
Original search/certificate credits and f2f3 residual interfaces are unchanged.
The full-cursor generation pattern and serializers are from released row607
by sess-20261214-0603-7a76. Generated values are not proof evidence.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed684 : Nat :=
  0x7bdafb58003fd7d47f7f576b750757fdb575d6bffed5d5d63adda003a8000300068d83a8ddb76dcddb76dfa8ed75ebd7fd5d1d077b6aed76be837d5d75fb7edfc37aebf6fdbffd7fffffffd5ef5d7df546c40dbed5add6bddbfed1daf41df7dd5b5fad7d5ac75eb76bdebdeef6ebfedf63df77beafb5007b5dbfdf5babeaeaed31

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
  "{\"schema_version\":1,\"session_id\":\"sess-20261214-0410-df99\"," ++
  "\"row\":684,\"w\":4273,\"e\":53,\"mode\":\"ordinary\",\"position\":49," ++
  "\"packed\":" ++ toString packed684 ++ ",\"cutoff\":" ++ toString cut ++
  ",\"encoded_actions\":" ++ toString actions ++ ",\"chunk_fuel\":32,\"max_segments\":64," ++
  "\"segments\":" ++ toString (cursors.length - 1) ++ ",\"fully_terminated\":" ++
  (if finished then "true" else "false") ++ ",\"cursors\":[" ++
  String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"

def main : IO Unit := do
  let initial : Cursor :=
    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],
      WitegNumericInstructions.expand (packed684 >>> 7))
  let cut := 2 ^ (packed684 % 128)
  if cut != 562949953421312 then
    throw <| IO.userError "Unexpected original cutoff"
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 721 then
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  let mut chunks := 0
  IO.FS.writeFile "row684-cursors.partial.json" (recordJson cut actionCount cursors false)
  while !current.1.isEmpty do
    if chunks >= 64 then
      throw <| IO.userError "Generation exceeded 64 full-cursor segments"
    match cachedAdvance WitegSingleExceptions.filter 4273 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Original segment failed: " ++ toString chunks)
    | some next =>
      current := next
      cursors := cursors ++ [next]
      chunks := chunks + 1
      IO.println ("Generated full cursor " ++ toString chunks ++
        "; pending=" ++ toString next.1.length ++
        "; code_zero=" ++ toString (next.2 == 0))
      IO.FS.writeFile "row684-cursors.partial.json" (recordJson cut actionCount cursors false)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Bound reached without the exact terminal cursor ([], 0)"
  if chunks == 0 then
    throw <| IO.userError "Unexpected empty computation"
  IO.FS.writeFile "row684-cursors.json" (recordJson cut actionCount cursors true)
  IO.println ("Wrote row684-cursors.json with " ++ toString chunks ++
    " full-cursor segments. Generated values remain untrusted.")
