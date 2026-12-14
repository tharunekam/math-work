import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 669.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0558-5a57.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.Ordinary21517.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed669 : Nat :=
  0x3ded7dac00004eba8fd6eafd0001faa0f57af7f506feddb407f5d6038ffabfabe3bd1f5dad6efeb5fd5f77d46ef5d775ff575007d5da0f5adaf5fd7bfefbfefbfeead758f6800027a04d77fd01dd756dede3fdff7fdff6bfb5fffdb5d46df7ed6bddbfed6fadf7adbdebdeedff6fb1efbbdf568ebdadfedbab5b32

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
      WitegNumericInstructions.expand (packed669 >>> 7))
  let cut := 2 ^ (packed669 % 128)
  let mut remainingCode := initial.2
  let mut encodedDigits := 0
  while remainingCode != 0 do
    encodedDigits := encodedDigits + 1
    remainingCode := remainingCode / 9
  if encodedDigits != 697 then
    throw <| IO.userError ("Unexpected encoded digit count: " ++ toString encodedDigits)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 22 do
    match cachedAdvance WitegSingleExceptions.filter 21517 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
    | some next =>
      if chunk < 21 && next.1.isEmpty then
        throw <| IO.userError ("Unexpected early finish: " ++ toString chunk)
      current := next
      cursors := cursors ++ [next]
      IO.println ("Generated cursor " ++ toString (chunk + 1) ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0558-5a57\",\"row\":669," ++
    "\"w\":21517,\"e\":53,\"mode\":\"ordinary\",\"position\":709," ++
    "\"packed\":" ++ toString packed669 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"encoded_digits\":" ++ toString encodedDigits ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row669-cursors.json" data
  IO.println "Wrote row669-cursors.json; all generated values remain untrusted data."
