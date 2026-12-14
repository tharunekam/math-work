import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 680.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0606-b3e8. Adapted from the proved session7a76 full-cursor generator.
Frozen original numerical target: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Later f2f3 dependency bytes are independently pinned by pins.json.
Original module: E1052H3Ced9.Remaining.Ordinary10337.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed680 : Nat :=
  0x1dffbffaba83aa718ee3b5db5b7df7d5aeb77407fd6bb4077beafbeaed7db5d6bad7bad7d75a37b476ba9effaffb51bad76beaed0001da3d5b4013d7507ad75efadaefd5d5d00741d475007ad7d6d7d5d5d6f55d6d1f56bd8eba3aebbb7eaf5ebedff5aedddbd7f6bdbdf7aeef75d77abaf6df7bdeef7fab406df6fb6fab5b35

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
      WitegNumericInstructions.expand (packed680 >>> 7))
  let cut := 2 ^ (packed680 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 699 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 64 do
    if !current.1.isEmpty then
      match cachedAdvance WitegSingleExceptions.filter 10337 53 .ordinary
          cut 32 current.1 current.2 with
      | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
      | some next =>
        current := next
        cursors := cursors ++ [next]
        IO.println ("Generated cursor " ++ toString (chunk + 1) ++
          "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0606-b3e8\",\"row\":680," ++
    "\"w\":10337,\"e\":53,\"mode\":\"ordinary\",\"position\":265," ++
    "\"packed\":" ++ toString packed680 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row680-cursors.json" data
  IO.println "Wrote row680-cursors.json; all generated values remain untrusted data."
