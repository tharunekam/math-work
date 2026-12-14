import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 727.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0557-1754.
Segmentation method: sess-20261214-0603-7a76, unchanged full-cursor checks.
Adaptation: sess-20261214-0557-1754 for this exact original row only.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.Ordinary17569.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed727 : Nat :=
  0xc6e8027a031dad756beb580009ed01fd476d758dbb7b5dadb59269bdedfd77df506f46e3edbaffbfeeac1fa93dedeb7b01b7ffdbfbffeddedfbbdbfffdff6adb768ffffbdf56d1b7b000000000600375ebdfaf7bd0001024da00375ebdfaf7bd7f5fff57fd580ebb5d5a6f5ffa003ea00ef68dfff56baefadafed1dd5afa8ddf7dbbfefb7fbf56db7aeefbd7778eef7ef7b7bfd5a031f6fb6fab5b33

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
      WitegNumericInstructions.expand (packed727 >>> 7))
  let cut := 2 ^ (packed727 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 879 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 28 do
    match cachedAdvance WitegSingleExceptions.filter 17569 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
    | some next =>
      if chunk < 27 && next.1.isEmpty then
        throw <| IO.userError ("Unexpected early finish: " ++ toString chunk)
      current := next
      cursors := cursors ++ [next]
      IO.println ("Generated cursor " ++ toString (chunk + 1) ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0557-1754\",\"row\":727," ++
    "\"w\":17569,\"e\":53,\"mode\":\"ordinary\",\"position\":547," ++
    "\"packed\":" ++ toString packed727 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row727-cursors.json" data
  IO.println "Wrote row727-cursors.json; all generated values remain untrusted data."
