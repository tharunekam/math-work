import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor data generator for original E1052 H3 packet row 763.
Session: sess-20261214-0607-026b.
Claim: 305439ed2ffc167d2a14e700c1ca23152123c00b.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary7229.lean.
Original search/certificate credits and f2f3 residual interfaces are unchanged.
The full-cursor generation pattern and serializers are from released row607
by sess-20261214-0603-7a76. The bounded dynamic loop follows released
row718 by sess-20261214-0410-df99. Generated values are not proof evidence.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed763 : Nat :=
  0x276b80038fab74637b77bfe80eb63ad6f7dff5f7afbdf7febefb5defefefedf7d5d40768e83d6fabbd7d6beac76daf41db5b71d01e375beadbadf1bd8dedf57f7dff7f7feab6f1b5ef6f57fd6edebd6fb401f5a341f5137401d1efaffb7fdb5a27bfeffbfea375dd77beaffbfeffb7d5b80d8ebad01f7ddf51d89deefa8e8f1fffe3aeaff5feffffaffffbfffeffffbfffeab75bb47fffdbbafab46dedef5dde3eadd5ddb1bd777bef7d5a30004f07576beaed7a3fdff57bded5d1bd6d7db7db6b5b31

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
  "\"row\":763,\"w\":7229,\"e\":53,\"mode\":\"ordinary\",\"position\":152," ++
  "\"packed\":" ++ toString packed763 ++ ",\"cutoff\":" ++ toString cut ++
  ",\"encoded_actions\":" ++ toString actions ++ ",\"chunk_fuel\":32,\"max_segments\":64," ++
  "\"segments\":" ++ toString (cursors.length - 1) ++ ",\"fully_terminated\":" ++
  (if finished then "true" else "false") ++ ",\"cursors\":[" ++
  String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"

def main : IO Unit := do
  let initial : Cursor :=
    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],
      WitegNumericInstructions.expand (packed763 >>> 7))
  let cut := 2 ^ (packed763 % 128)
  if cut != 562949953421312 then
    throw <| IO.userError "Unexpected original cutoff"
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 1131 then
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  let mut chunks := 0
  IO.FS.writeFile "row763-cursors.partial.json" (recordJson cut actionCount cursors false)
  while !current.1.isEmpty do
    if chunks >= 64 then
      throw <| IO.userError "Generation exceeded 64 full-cursor segments"
    match cachedAdvance WitegSingleExceptions.filter 7229 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Original segment failed: " ++ toString chunks)
    | some next =>
      current := next
      cursors := cursors ++ [next]
      chunks := chunks + 1
      IO.println ("Generated full cursor " ++ toString chunks ++
        "; pending=" ++ toString next.1.length ++
        "; code_zero=" ++ toString (next.2 == 0))
      IO.FS.writeFile "row763-cursors.partial.json" (recordJson cut actionCount cursors false)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Bound reached without the exact terminal cursor ([], 0)"
  if chunks == 0 then
    throw <| IO.userError "Unexpected empty computation"
  IO.FS.writeFile "row763-cursors.json" (recordJson cut actionCount cursors true)
  IO.println ("Wrote row763-cursors.json with " ++ toString chunks ++
    " full-cursor segments. Generated values remain untrusted.")
