import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor generator for original E1052 H3 packet row760.
Session: sess-20261214-0559-941d.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original Witeg/d425/324f/ced9/f2f3 mathematics and certificates are unchanged.
Adapted from session7a76's accepted Row607 generation method.
Every emitted transition still requires an independent kernel proof.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed685 : Nat :=
  0x3b400756fe8d75f7f46bafbfafaea00f5adbaeebba9b1b757fd5f51daf7f5ae00009b5dadba00eb89b75a75ed71d7b5dfabdedd0ddb7ed7fd44ddafbb5bbbfefefffbfafffb501f7d5dadbfafad7fdab6df5aeed1d6d18f563ed8fb6036ddd6ebaea376bb5ad77fab5dbb7db6b1fafadf57b7d5befebfb7780875f7eda000e0fbfa00926d1eb6dfbfafeb7ffdec75ff51db7af7af5f5f577afafeafffbfff6df6edef7d5a3b6803dbd5d0183a3a03a369bbb6ef575d5f6c75ddb1fbeaebadd5d5b33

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
  unless cut == 2251799813685248 do
    throw <| IO.userError "Unexpected original cutoff"
  let mut remainingCode := initial.2
  let mut encodedActions := 0
  while remainingCode != 0 do
    encodedActions := encodedActions + 1
    remainingCode := remainingCode / 9
  unless encodedActions == 1084 do
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString encodedActions)
  let mut cursors := [initial]
  let mut current := initial
  let mut chunks := 0
  -- The full worklist terminates generation; instruction exhaustion alone does not.
  while !current.1.isEmpty do
    if chunks ≥ 512 then
      throw <| IO.userError "Generation segment bound reached; no completion"
    match cachedAdvance WitegSingleExceptions.filter 5897 53 .ordinary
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
  let data := "{\"session_id\":\"sess-20261214-0559-941d\",\"row\":760," ++
    "\"w\":5897,\"e\":53,\"mode\":\"ordinary\",\"position\":103," ++
    "\"packed\":" ++ toString packed685 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"encoded_actions\":" ++ toString encodedActions ++
    ",\"chunk_fuel\":16,\"segments\":" ++ toString chunks ++
    ",\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row760-cursors.json" data
  IO.println "Wrote row760-cursors.json; these are untrusted generation results."
