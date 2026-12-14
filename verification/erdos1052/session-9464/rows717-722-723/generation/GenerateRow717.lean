import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 717.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0558-9464.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.Ordinary3041.
Adapted from the accepted Row656 generator by sess-20261214-0559-b74a;
complete-cursor segmentation method by session7a76, residual adapter by f2f3.
The 851 encoded digits are diagnostic, not the number of executed transitions.
Fuel-32 generation continues through zero-code tails to exactly ([], 0).
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed717 : Nat :=
  0x76b80eb57d6fa00fb5d60fab77d1db6badbea0fd7506e0ef51f46eb5baff56fa8ef7d5d6fa00ef5bc1f5bbe8375bb7d1dd76d75eefbef6fbd5ffff6f51dda7d5bdff76ff7fdf7fdfeaf7d6800ffb563ac6d00007d7df6f51d803abbaba3aed01d741d6ed77fabb01d5f6bebeadbedfeafbf7ffeffffdffffbffff6bfebabbb7dffff6bdf5ebdbbddef7d5a0ed7db6b5ff5b5ded31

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
      WitegNumericInstructions.expand (packed717 >>> 7))
  let cut := 2 ^ (packed717 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 851 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  let mut segmentCount := 0
  while !(current.1.isEmpty && current.2 == 0) do
    if segmentCount >= 256 then
      throw <| IO.userError "Full-cursor segment bound 256 exhausted"
    if current.1.isEmpty then
      throw <| IO.userError "Empty pending list with nonzero code"
    match cachedAdvance WitegSingleExceptions.filter 3041 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Segment failed: " ++ toString segmentCount)
    | some next =>
      current := next
      cursors := cursors ++ [next]
      segmentCount := segmentCount + 1
      IO.println ("Generated cursor " ++ toString segmentCount ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0558-9464\",\"row\":717," ++
    "\"w\":3041,\"e\":53,\"mode\":\"ordinary\",\"position\":13," ++
    "\"packed\":" ++ toString packed717 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"max_segments\":256,\"segments\":" ++ toString segmentCount ++ "," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row717-cursors.json" data
  IO.println "Wrote row717-cursors.json; all generated values remain untrusted data."
