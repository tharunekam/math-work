import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 668.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0559-b74a.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.Ordinary12437.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed668 : Nat :=
  0x3b5c07475f5bb1f6aedef575bd7eb7dfeb7d6debfb500006ffdffaaf1bbebfed5befda803ad1f51baebbeebf5a3edd475adf5b5f56bfebeb5bbbbffd40001efbedd5b7debf7507da3abb5d75ba803d1f57daf57aeadd6ebdb40758db7fd7fdaebb775d46ffbfd7abbb7df6f5ddeef7beaea0c76bedb5f56ed2d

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
      WitegNumericInstructions.expand (packed668 >>> 7))
  let cut := 2 ^ (packed668 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 675 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 22 do
    match cachedAdvance WitegSingleExceptions.filter 12437 53 .ordinary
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
  let data := "{\"session_id\":\"sess-20261214-0559-b74a\",\"row\":668," ++
    "\"w\":12437,\"e\":53,\"mode\":\"ordinary\",\"position\":348," ++
    "\"packed\":" ++ toString packed668 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row668-cursors.json" data
  IO.println "Wrote row668-cursors.json; all generated values remain untrusted data."
