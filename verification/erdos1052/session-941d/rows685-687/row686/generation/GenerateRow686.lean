import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor generator for original E1052 H3 packet row686.
Session: sess-20261214-0559-941d.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original Witeg/d425/324f/ced9/f2f3 mathematics and certificates are unchanged.
Adapted from session7a76's accepted Row607 generation method.
Every emitted transition still requires an independent kernel proof.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed686 : Nat :=
  0x780000da38f4049ed7df7fd40007580ec7adbbefffff7fdfff5d7daff6ea3f6b5dea03af7a3ff7bb75f6ba8dd7b7dfdef500018dd6eb476eb6befa83ad747afb46ebaebfeffbb5d474744f5fa03a3a26d13c7fffbfeffaeadd6ed04ffa000204f7fffdff6ffb75ffff7beebfbdaea36f6f7aeef7defaba83bd5db5eed1bedb5f56ed2e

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
      WitegNumericInstructions.expand (packed686 >>> 7))
  let cut := 2 ^ (packed686 % 128)
  unless cut == 70368744177664 do
    throw <| IO.userError "Unexpected original cutoff"
  let mut remainingCode := initial.2
  let mut encodedActions := 0
  while remainingCode != 0 do
    encodedActions := encodedActions + 1
    remainingCode := remainingCode / 9
  unless encodedActions == 745 do
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString encodedActions)
  let mut cursors := [initial]
  let mut current := initial
  let mut chunks := 0
  -- The full worklist terminates generation; instruction exhaustion alone does not.
  while !current.1.isEmpty do
    if chunks ≥ 512 then
      throw <| IO.userError "Generation segment bound reached; no completion"
    match cachedAdvance WitegSingleExceptions.filter 15581 53 .ordinary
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
  let data := "{\"session_id\":\"sess-20261214-0559-941d\",\"row\":686," ++
    "\"w\":15581,\"e\":53,\"mode\":\"ordinary\",\"position\":475," ++
    "\"packed\":" ++ toString packed686 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"encoded_actions\":" ++ toString encodedActions ++
    ",\"chunk_fuel\":16,\"segments\":" ++ toString chunks ++
    ",\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row686-cursors.json" data
  IO.println "Wrote row686-cursors.json; these are untrusted generation results."
