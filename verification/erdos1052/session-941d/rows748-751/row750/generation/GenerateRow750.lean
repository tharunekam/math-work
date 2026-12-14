import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor generator for original E1052 H3 packet row750.
Session: sess-20261214-0559-941d.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original Witeg/d425/324f/ced9/f2f3 mathematics and certificates are unchanged.
Adapted from session7a76's accepted Row607 generation method.
Every emitted transition still requires an independent kernel proof.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed685 : Nat :=
  0xeba3756dd40775d07b5feff547befbefdf7eaed7bdafdafb6800ddbdef7bf6bfea8ebb407daeb75adf5afae8ffab5ebabeaeb5dafa8ebb4007aaeb68fab401feffabab5defab6ddb5f57bb7fdafa80edd75f577dad8ef5adbbea3b6faddefbadbd76b1f5f6b7defed7d1dea0ebaf1b8faddd5bad75ebdef5effdabaeb5b7d6beff5beb6f7af7bb7fd8edeb7d68eb763eaf7d756ebdebdeeedff6fb0075e8fd5b77a3df74f7ddef7bbeeff5680ed7b475fedd7fb6ffb7ab5b34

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

def main : IO Unit := do
  let initial : Cursor :=
    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],
      WitegNumericInstructions.expand (packed685 >>> 7))
  let cut := 2 ^ (packed685 % 128)
  unless cut == 4503599627370496 do
    throw <| IO.userError "Unexpected original cutoff"
  let mut remainingCode := initial.2
  let mut encodedActions := 0
  while remainingCode != 0 do
    encodedActions := encodedActions + 1
    remainingCode := remainingCode / 9
  unless encodedActions == 1044 do
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString encodedActions)
  let mut cursors := [initial]
  let mut current := initial
  let mut chunks := 0
  -- The full worklist terminates generation; instruction exhaustion alone does not.
  while !current.1.isEmpty do
    if chunks ≥ 512 then
      throw <| IO.userError "Generation segment bound reached; no completion"
    match cachedAdvance WitegSingleExceptions.filter 20101 53 .ordinary
        cut 16 current.1 current.2 with
    | none => throw <| IO.userError ("Original segment failed: " ++ toString chunks)
    | some next =>
      current := next
      cursors := cursors ++ [next]
      chunks := chunks + 1
      IO.println ("Generated cursor " ++ toString chunks ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0559-941d\",\"row\":750," ++
    "\"w\":20101,\"e\":53,\"mode\":\"ordinary\",\"position\":651," ++
    "\"packed\":" ++ toString packed685 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"encoded_actions\":" ++ toString encodedActions ++
    ",\"chunk_fuel\":16,\"segments\":" ++ toString chunks ++
    ",\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row750-cursors.json" data
  IO.println "Wrote row750-cursors.json; these are untrusted generation results."
