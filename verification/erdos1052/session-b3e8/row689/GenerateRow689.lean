import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 689.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0606-b3e8. Adapted from the proved session7a76 full-cursor generator.
Frozen original numerical target: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Later f2f3 dependency bytes are independently pinned by pins.json.
Original module: E1052H3Ced9.Remaining.Ordinary15737.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed689 : Nat :=
  0xfa83ea3a3bf8efeffaeb76eed7fd8318dddaffbfeffb7db5bf57ff7ff7ff6b7ffdfff7f6b6b6ed8310fb6b7db5b6f5f6bb5aebdb007471d47bd1d75b7a9d75baf7fdff7fd5db775f7beac78db68e8da6f7fdff7fd7fffdffff7fffdab6dda3ed6d1b7b1dd75db7abfbfdb7df7aeef1f5df6fef7dfead131b463a37df7d5b75fb6fab5b32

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
      WitegNumericInstructions.expand (packed689 >>> 7))
  let cut := 2 ^ (packed689 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 778 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 64 do
    if !current.1.isEmpty then
      match cachedAdvance WitegSingleExceptions.filter 15737 53 .ordinary
          cut 32 current.1 current.2 with
      | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
      | some next =>
        current := next
        cursors := cursors ++ [next]
        IO.println ("Generated cursor " ++ toString (chunk + 1) ++
          "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0606-b3e8\",\"row\":689," ++
    "\"w\":15737,\"e\":53,\"mode\":\"ordinary\",\"position\":480," ++
    "\"packed\":" ++ toString packed689 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row689-cursors.json" data
  IO.println "Wrote row689-cursors.json; all generated values remain untrusted data."
