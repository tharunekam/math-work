import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 722.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0558-9464.
Adapted from b74a's successful row667 producer and 7a76's segmentation method.
Original Witeg/d425/324f/ced9/f2f3 and inherited authorship is preserved.
The encoded instruction count is not a claimed terminal action count.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.Ordinary13249.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed722 : Nat :=
  0x1dae3e803ebd0001f58ebea00f47d75ff51deb7aebf5ff5ff5adebeafabefa800000ddaf7d7d58eb5f6bdafabeb5a3ab6f7d4751f5afad75b7b5dafb6befeea00c18e8fab1d5ebd6bf77bdff5ff6afabaedaf6baddbb68ed6bfeffb7bdeaffb7afabea37dbad63800ed1ddb5f7d56806dd77af57d5bf575d6eb5ed7dff57576eddad6ebaed7b5befebfb77bb7bdf568ec76d77b6d6beaed36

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
      WitegNumericInstructions.expand (packed722 >>> 7))
  let cut := 2 ^ (packed722 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 840 then
    throw <| IO.userError ("Unexpected encoded instruction count: " ++ toString actionCount)
  let maxSegments : Nat := 256
  let mut cursors := [initial]
  let mut current := initial
  let mut segments := 0
  let mut finished := false
  for chunk in List.range maxSegments do
    if !finished then
      match cachedAdvance WitegSingleExceptions.filter 13249 53 .ordinary
          cut 32 current.1 current.2 with
      | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
      | some next =>
        current := next
        cursors := cursors ++ [next]
        segments := segments + 1
        if next.1.isEmpty then
          unless next.2 == 0 do
            throw <| IO.userError "Empty pending work has nonzero remaining code"
          finished := true
        IO.println ("Generated cursor " ++ toString segments ++
          "; pending=" ++ toString next.1.length)
  unless finished && current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Fixed segment bound reached before exact ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0558-9464\",\"row\":722," ++
    "\"w\":13249,\"e\":53,\"mode\":\"ordinary\",\"position\":382," ++
    "\"packed\":" ++ toString packed722 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"segments\":" ++ toString segments ++ ",\"max_segments\":" ++
    toString maxSegments ++ "," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row722-cursors.json" data
  IO.println "Wrote row722-cursors.json; all generated values remain untrusted data."
