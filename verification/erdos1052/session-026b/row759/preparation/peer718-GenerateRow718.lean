import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor data generator for original E1052 H3 packet row 718.
Session: sess-20261214-0410-df99.
Claim: a2ea2ceeb20e9fa723ff287722237e1afbc03626.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary19961.lean.
Original search/certificate credits and f2f3 residual interfaces are unchanged.
The full-cursor generation pattern and serializers are from released row607
by sess-20261214-0603-7a76. Generated values are not proof evidence.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed718 : Nat :=
  0x4eaed6003add7583aeb6f51f55df576aefabebeba0fd5fbebf5efd5eae00c0007d575d7b68c000777f57dabb76d7daf5b6beff5beb60276800e37fd5d53b404f5bfeaea9fb5b680eeadbbaeac7d1b6b5f7dfeb7dfeff7faffffabeff5b7afed401daed6bed1d7db5baebd07a3e8faeffaeadd6ed1ff6eebead1b7b7bd7778f7fffab6debbef7f6ddedf7bead180eafb6ed6daeadd37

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
  "\"row\":718,\"w\":19961,\"e\":53,\"mode\":\"ordinary\",\"position\":645," ++
  "\"packed\":" ++ toString packed718 ++ ",\"cutoff\":" ++ toString cut ++
  ",\"encoded_actions\":" ++ toString actions ++ ",\"chunk_fuel\":32,\"max_segments\":64," ++
  "\"segments\":" ++ toString (cursors.length - 1) ++ ",\"fully_terminated\":" ++
  (if finished then "true" else "false") ++ ",\"cursors\":[" ++
  String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"

def main : IO Unit := do
  let initial : Cursor :=
    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],
      WitegNumericInstructions.expand (packed718 >>> 7))
  let cut := 2 ^ (packed718 % 128)
  if cut != 36028797018963968 then
    throw <| IO.userError "Unexpected original cutoff"
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 830 then
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  let mut chunks := 0
  IO.FS.writeFile "row718-cursors.partial.json" (recordJson cut actionCount cursors false)
  while !current.1.isEmpty do
    if chunks >= 64 then
      throw <| IO.userError "Generation exceeded 64 full-cursor segments"
    match cachedAdvance WitegSingleExceptions.filter 19961 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Original segment failed: " ++ toString chunks)
    | some next =>
      current := next
      cursors := cursors ++ [next]
      chunks := chunks + 1
      IO.println ("Generated full cursor " ++ toString chunks ++
        "; pending=" ++ toString next.1.length ++
        "; code_zero=" ++ toString (next.2 == 0))
      IO.FS.writeFile "row718-cursors.partial.json" (recordJson cut actionCount cursors false)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Bound reached without the exact terminal cursor ([], 0)"
  if chunks == 0 then
    throw <| IO.userError "Unexpected empty computation"
  IO.FS.writeFile "row718-cursors.json" (recordJson cut actionCount cursors true)
  IO.println ("Wrote row718-cursors.json with " ++ toString chunks ++
    " full-cursor segments. Generated values remain untrusted.")
