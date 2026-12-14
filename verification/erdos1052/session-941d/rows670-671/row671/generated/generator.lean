import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted cursor-data generator for original E1052 H3 manifest row 671.
Every emitted full-cursor transition must subsequently be proved independently
by decide +kernel. Generating data is not proof acceptance.

Session: sess-20261214-0559-941d.
Frozen original: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.Ordinary6761.
The original Witeg/numeric certificate credits and f2f3 residual/cache adapter
are preserved. Adapted from session7a76's accepted Row607 fuel32 method.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed671 : Nat :=
  0x371f4007a26fabeb7ff7ffd5f6f7d5dafaa1fa3ebeb47beb7ebdff5ffffff7fffffd57d5d7debdaeda00003d00768f6bd7401bbd7afb1bafb77baeef7f5f6ef7eff5dfffffffeffffbfffffffffffffffebbfffdffffffff5ffffffff7fffffffffffffffeabb5bea376aeededebbbddef7d5a3b1dafb6d6beaed2c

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
      WitegNumericInstructions.expand (packed671 >>> 7))
  let cut := 2 ^ (packed671 % 128)
  let mut remainingCode := initial.2
  let mut encodedActions := 0
  while remainingCode != 0 do
    encodedActions := encodedActions + 1
    remainingCode := remainingCode / 9
  if encodedActions != 776 then
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString encodedActions)
  if cut != 17592186044416 then
    throw <| IO.userError ("Unexpected original cutoff: " ++ toString cut)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 25 do
    match cachedAdvance WitegSingleExceptions.filter 6761 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
    | some next =>
      if chunk < 24 && next.1.isEmpty then
        throw <| IO.userError ("Unexpected early finish: " ++ toString chunk)
      current := next
      cursors := cursors ++ [next]
      IO.println ("Generated cursor " ++ toString (chunk + 1) ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0559-941d\",\"row\":671," ++
    "\"w\":6761,\"e\":53,\"mode\":\"ordinary\",\"position\":136," ++
    "\"packed\":" ++ toString packed671 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"encoded_actions\":" ++ toString encodedActions ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row671-cursors.json" data
  IO.println "Wrote row671-cursors.json; every generated value remains untrusted."
