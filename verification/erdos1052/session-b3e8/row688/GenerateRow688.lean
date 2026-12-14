import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 688.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0606-b3e8. Adapted from the proved session7a76 full-cursor generator.
Frozen original numerical target: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Later f2f3 dependency bytes are independently pinned by pins.json.
Original module: E1052H3Ced9.Remaining.Ordinary24181.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed688 : Nat :=
  0x1eb77401f7fad00075df6dea3b5daed76bbd401debeef6bbdbababe89d126d757bf7eff7faffffaad8000eddeb7fd56deaef7d5ad6fa83bfdff57db5d5b3636eaffffbfffeab6ffabb401defbedeefbedf51bd75b76edafb57ad1d6d1babbb77d6d006d1b5dad7d7a3eadb6eddf5b7bfb6f6f7debbbdef6fbdef7dfead018dfb6fab5b33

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
      WitegNumericInstructions.expand (packed688 >>> 7))
  let cut := 2 ^ (packed688 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 743 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 64 do
    if !current.1.isEmpty then
      match cachedAdvance WitegSingleExceptions.filter 24181 53 .ordinary
          cut 32 current.1 current.2 with
      | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
      | some next =>
        current := next
        cursors := cursors ++ [next]
        IO.println ("Generated cursor " ++ toString (chunk + 1) ++
          "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0606-b3e8\",\"row\":688," ++
    "\"w\":24181,\"e\":53,\"mode\":\"ordinary\",\"position\":824," ++
    "\"packed\":" ++ toString packed688 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row688-cursors.json" data
  IO.println "Wrote row688-cursors.json; all generated values remain untrusted data."
