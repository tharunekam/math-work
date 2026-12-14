import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 725.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0558-5a57.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.SixHoles2957.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed725 : Nat :=
  0xf0001f501defa80eeb7d58da0ef56eb7bddfea03b77deadd75b68efabdbeaeefd07affbfeaeaeefaffb7db5077a3ad75efbea0faf5f7d5f6ddb5f575076bd6d83ed6f46f5f55ff7fdff6ad75bb4006eb7dbad6f463eadebf6eb5bd7d400701c1df57d7fa0eebadda3eaddafa3baddafafadff7fda3a36bf56dafd7fbfffebfffed7df57fffdb7f7f5d7da8dbdbdebbbdf7bead06fb6d6bb5ded37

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
      WitegNumericInstructions.expand (packed725 >>> 7))
  let cut := 2 ^ (packed725 % 128)
  let mut remainingCode := initial.2
  let mut encodedDigits := 0
  while remainingCode != 0 do
    encodedDigits := encodedDigits + 1
    remainingCode := remainingCode / 9
  if encodedDigits != 874 then
    throw <| IO.userError ("Unexpected encoded digit count: " ++ toString encodedDigits)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 64 do
    if current.1.isEmpty && current.2 == 0 then
      break
    match cachedAdvance WitegSingleExceptions.filter 2957 53 .sixHoles
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
    | some next =>
      current := next
      cursors := cursors ++ [next]
      IO.println ("Generated cursor " ++ toString (chunk + 1) ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0558-5a57\",\"row\":725," ++
    "\"w\":2957,\"e\":53,\"mode\":\"sixHoles\",\"position\":3," ++
    "\"packed\":" ++ toString packed725 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"encoded_digits\":" ++ toString encodedDigits ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row725-cursors.json" data
  IO.println "Wrote row725-cursors.json; all generated values remain untrusted data."
