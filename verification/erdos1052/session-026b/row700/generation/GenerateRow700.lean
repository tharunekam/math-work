import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 700.
Adapted from session7a76's verified row607 full-cursor segmentation method.
Original Witeg/d425/324f/ced9/f2f3 sources and mathematical credit are preserved.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0607-026b.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.Ordinary22133.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed700 : Nat :=
  0x7f6d700000007d0007a0f46ed1b75ffe034fa9dbeb03d6dbeba9f56035b7dfff577beaffffffbffffff6ad0ceba0ed6c75efade6dd6f7f9d7bb77fefff7fffffddbbfffffffffffbfffffeab6dd63dda3b5b460003b5da3adafb5d1bb7edafbd5fd6b07760dbb6ff8dbfdff57f558ddfead7db7603aadb076ef7befbebfb77bb6f7bead1db6bedbab5b36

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
      WitegNumericInstructions.expand (packed700 >>> 7))
  let cut := 2 ^ (packed700 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 809 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 26 do
    match cachedAdvance WitegSingleExceptions.filter 22133 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
    | some next =>
      if chunk < 25 && next.1.isEmpty then
        throw <| IO.userError ("Unexpected early finish: " ++ toString chunk)
      current := next
      cursors := cursors ++ [next]
      IO.println ("Generated cursor " ++ toString (chunk + 1) ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0607-026b\",\"row\":700," ++
    "\"w\":22133,\"e\":53,\"mode\":\"ordinary\",\"position\":741," ++
    "\"packed\":" ++ toString packed700 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row700-cursors.json" data
  IO.println "Wrote row700-cursors.json; all generated values remain untrusted data."
