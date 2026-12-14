import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 699.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0558-5a57.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.SixHoles19913.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed699 : Nat :=
  0x1e003efabedad83e83f57b5bf5f5683feae8eba00000f6d1f5affab63eb5d7dabfed58efabb75f57683ada0ffbfeffbfeffb51fbeaedb41d60fb757756bead1daedf6ea00000e838ebaf6f51b80eff57fab6fa8ea3ed5d75ddb7dbfeddb7dba8eb5aeddf7ddf7befbee0eb5d6edefbeefbb7befb7fd7fdff6aeddb5d5ddbdebbbddef7d5a37db6b5b38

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
      WitegNumericInstructions.expand (packed699 >>> 7))
  let cut := 2 ^ (packed699 % 128)
  let mut remainingCode := initial.2
  let mut encodedDigits := 0
  while remainingCode != 0 do
    encodedDigits := encodedDigits + 1
    remainingCode := remainingCode / 9
  if encodedDigits != 769 then
    throw <| IO.userError ("Unexpected encoded digit count: " ++ toString encodedDigits)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 64 do
    if current.1.isEmpty && current.2 == 0 then
      break
    match cachedAdvance WitegSingleExceptions.filter 19913 53 .sixHoles
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
    | some next =>
      current := next
      cursors := cursors ++ [next]
      IO.println ("Generated cursor " ++ toString (chunk + 1) ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0558-5a57\",\"row\":699," ++
    "\"w\":19913,\"e\":53,\"mode\":\"sixHoles\",\"position\":60," ++
    "\"packed\":" ++ toString packed699 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"encoded_digits\":" ++ toString encodedDigits ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row699-cursors.json" data
  IO.println "Wrote row699-cursors.json; all generated values remain untrusted data."
