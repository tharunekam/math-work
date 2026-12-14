import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor data generator for original E1052 H3 packet row 764.
Session: sess-20261214-0607-026b.
Claim: 733a8feb231069906739533002955426888c8450.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary14653.lean.
Original search/certificate credits and f2f3 residual interfaces are unchanged.
The full-cursor generation pattern and serializers are from released row607
by sess-20261214-0603-7a76. The bounded dynamic loop follows released
row718 by sess-20261214-0410-df99. Generated values are not proof evidence.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed764 : Nat :=
  0x1da3fb6b80f1effaf57449d6b40007f5ebb6f5ed7ad7f5ddf576b07adbaef41d76bfeb1dd6fbfbd6ef538e383eadafbbfd40007fdaba003af5ba3a3a3eaeb6f5adededefd75bdef57ed6ebbfabb776febfadfff7b407daeb6f56daeadb7d75d75beaeed1d6d18e0f5dd6b503ed6f5bd0eadfbf7ed7fffd5aeedf58f7ed6fbfafedde3d01ac7689d126d7fffd5b7603adf5777a0edbfffeafafeddeedef7d5a3b41eaf1edeae8df56f6beff5b1dd7a9eff4f7ec7bf7eff7faffffbfffeaeb6bedbbdb6b5b33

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
  "\"row\":764,\"w\":14653,\"e\":53,\"mode\":\"ordinary\",\"position\":440," ++
  "\"packed\":" ++ toString packed764 ++ ",\"cutoff\":" ++ toString cut ++
  ",\"encoded_actions\":" ++ toString actions ++ ",\"chunk_fuel\":32,\"max_segments\":64," ++
  "\"segments\":" ++ toString (cursors.length - 1) ++ ",\"fully_terminated\":" ++
  (if finished then "true" else "false") ++ ",\"cursors\":[" ++
  String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"

def main : IO Unit := do
  let initial : Cursor :=
    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],
      WitegNumericInstructions.expand (packed764 >>> 7))
  let cut := 2 ^ (packed764 % 128)
  if cut != 2251799813685248 then
    throw <| IO.userError "Unexpected original cutoff"
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 1119 then
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  let mut chunks := 0
  IO.FS.writeFile "row764-cursors.partial.json" (recordJson cut actionCount cursors false)
  while !current.1.isEmpty do
    if chunks >= 64 then
      throw <| IO.userError "Generation exceeded 64 full-cursor segments"
    match cachedAdvance WitegSingleExceptions.filter 14653 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Original segment failed: " ++ toString chunks)
    | some next =>
      current := next
      cursors := cursors ++ [next]
      chunks := chunks + 1
      IO.println ("Generated full cursor " ++ toString chunks ++
        "; pending=" ++ toString next.1.length ++
        "; code_zero=" ++ toString (next.2 == 0))
      IO.FS.writeFile "row764-cursors.partial.json" (recordJson cut actionCount cursors false)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Bound reached without the exact terminal cursor ([], 0)"
  if chunks == 0 then
    throw <| IO.userError "Unexpected empty computation"
  IO.FS.writeFile "row764-cursors.json" (recordJson cut actionCount cursors true)
  IO.println ("Wrote row764-cursors.json with " ++ toString chunks ++
    " full-cursor segments. Generated values remain untrusted.")
