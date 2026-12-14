import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor generator for original E1052 H3 packet row670.
Session: sess-20261214-0559-941d.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original Witeg/d425/324f/ced9/f2f3 mathematics and certificates are unchanged.
Adapted from session7a76's accepted Row607 generation method.
Every emitted transition still requires an independent kernel proof.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed670 : Nat :=
  0x1e000ef7d406e3dfdafefeabdeb4757da0db68faebeda3eaeeddfeba803a3a375d7a3afeffaea3aebd7add77aeaed7d5da0eeabbb4043d7fffa80ffaa3ab53feaffaaf57a021df5f6ea3af7d7575bfffdffff5ffff5d5f7d7d47da3ff404f1feffaffaebfebfedfd7dfdff5751f56bdbdebbbddef7d5a37db6b5b36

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
      WitegNumericInstructions.expand (packed670 >>> 7))
  let cut := 2 ^ (packed670 % 128)
  unless cut == 18014398509481984 do
    throw <| IO.userError "Unexpected original cutoff"
  let mut remainingCode := initial.2
  let mut encodedActions := 0
  while remainingCode != 0 do
    encodedActions := encodedActions + 1
    remainingCode := remainingCode / 9
  unless encodedActions == 704 do
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString encodedActions)
  let mut cursors := [initial]
  let mut current := initial
  let mut chunks := 0
  -- The full worklist terminates generation; instruction exhaustion alone does not.
  while !current.1.isEmpty do
    if chunks ≥ 512 then
      throw <| IO.userError "Generation segment bound reached; no completion"
    match cachedAdvance WitegSingleExceptions.filter 5309 53 .ordinary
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
  let data := "{\"session_id\":\"sess-20261214-0559-941d\",\"row\":670," ++
    "\"w\":5309,\"e\":53,\"mode\":\"ordinary\",\"position\":84," ++
    "\"packed\":" ++ toString packed670 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"encoded_actions\":" ++ toString encodedActions ++
    ",\"chunk_fuel\":16,\"segments\":" ++ toString chunks ++
    ",\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row670-cursors.json" data
  IO.println "Wrote row670-cursors.json; these are untrusted generation results."
