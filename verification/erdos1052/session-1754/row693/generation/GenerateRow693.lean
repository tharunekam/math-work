import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 693.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0557-1754.
Segmentation method: sess-20261214-0603-7a76, unchanged full-cursor checks.
Adaptation: sess-20261214-0557-1754 for this exact original row only.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.Ordinary3209.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed693 : Nat :=
  0xdc1f7ab83afbd5defeda003efabadf506b1bebeb5ff6afa8000000000fa8ff5e3edd5ddda3dbeddedddedddff47ab7adbda3fd7ffbfeffffb4004fabbafad0074063da37d5ea7675bdff57dbfffeffffdbbea83d13a37b47adf7df5747afbeafbd5f5beafaebeaed01ff7fdbd5d6fa8fbdf5f6bb77d6babbb7bd777bbdefaba89bedb5f56ed33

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
      WitegNumericInstructions.expand (packed693 >>> 7))
  let cut := 2 ^ (packed693 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 764 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 24 do
    match cachedAdvance WitegSingleExceptions.filter 3209 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
    | some next =>
      if chunk < 23 && next.1.isEmpty then
        throw <| IO.userError ("Unexpected early finish: " ++ toString chunk)
      current := next
      cursors := cursors ++ [next]
      IO.println ("Generated cursor " ++ toString (chunk + 1) ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0557-1754\",\"row\":693," ++
    "\"w\":3209,\"e\":53,\"mode\":\"ordinary\",\"position\":16," ++
    "\"packed\":" ++ toString packed693 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row693-cursors.json" data
  IO.println "Wrote row693-cursors.json; all generated values remain untrusted data."
