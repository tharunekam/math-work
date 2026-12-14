import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 646.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0603-7a76.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.SixHoles6553.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed646 : Nat :=
  0xf000063ad76b6bfdff5007fd6beaebaec7576e80c60876f575afb46db5dbbe80c01d58eadf6b1eb7d5b7beb77adbdf500d4757fb5aebaec6bb75ddbdf76bb6f7d7b7d5d58307476c75bf40063d1db7d5b7ebfeabfffeffffaadd6ffabb41daed6bfed68dbdbdebbbddef7d5a37db6b5b38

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
      WitegNumericInstructions.expand (packed646 >>> 7))
  let cut := 2 ^ (packed646 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 619 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 20 do
    match cachedAdvance WitegSingleExceptions.filter 6553 53 .sixHoles
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
    | some next =>
      if chunk < 19 && next.1.isEmpty then
        throw <| IO.userError ("Unexpected early finish: " ++ toString chunk)
      current := next
      cursors := cursors ++ [next]
      IO.println ("Generated cursor " ++ toString (chunk + 1) ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0603-7a76\",\"row\":646," ++
    "\"w\":6553,\"e\":53,\"mode\":\"sixHoles\",\"position\":20," ++
    "\"packed\":" ++ toString packed646 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row646-cursors.json" data
  IO.println "Wrote row646-cursors.json; all generated values remain untrusted data."
