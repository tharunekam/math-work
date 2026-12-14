import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 706.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0606-b3e8. Adapted from the proved session7a76 full-cursor generator.
Frozen original numerical target: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Later f2f3 dependency bytes are independently pinned by pins.json.
Original module: E1052H3Ced9.Remaining.Ordinary15569.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed706 : Nat :=
  0x1f6fa83ed07ad83d6de8dd076809b0136eeef56f7fefffab68ed77df757f7ff7f7ff7f7ff7ffabfeafffbffefed6d6ddb0741dbbab5fd5d7b6000ebd7bdff7fdff576ebaeed7d5d01f5d6bfffeffffbfffed5d7affabb407dadd0074746e3fd7d5b7bfefbfeafbeac6dec75eed75d76b7abfbfdb7df7aeef06dd7b5d7af5c75ebd6fb7def7dfead137d75fb6fab5b2e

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
      WitegNumericInstructions.expand (packed706 >>> 7))
  let cut := 2 ^ (packed706 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 838 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 64 do
    if !current.1.isEmpty then
      match cachedAdvance WitegSingleExceptions.filter 15569 53 .ordinary
          cut 32 current.1 current.2 with
      | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
      | some next =>
        current := next
        cursors := cursors ++ [next]
        IO.println ("Generated cursor " ++ toString (chunk + 1) ++
          "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0606-b3e8\",\"row\":706," ++
    "\"w\":15569,\"e\":53,\"mode\":\"ordinary\",\"position\":474," ++
    "\"packed\":" ++ toString packed706 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row706-cursors.json" data
  IO.println "Wrote row706-cursors.json; all generated values remain untrusted data."
