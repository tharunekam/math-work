import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 682.
Adapted from the verified session7a76 row607 generator, with original
Witeg/d425/324f/ced9/f2f3 authorship preserved.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0559-qx4d.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.Ordinary16381.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed682 : Nat :=
  0x1b75ddaed7d476eed7db5f576ebab7d007ed1db7576eed1375dafbea00ebbeaedda3bdf51daeed0637d7db5f7d4775775aebb775d41f5def5f5f6d6d75aed76edaffae802751d1f51f5def4637a375daf6bb5ddb5dfeffafb7fdab75ebeaed001d6ebb75bb7680e3bb1dbbde3fdff577ad68ed6bdbdebbbddef7d5a37db6b5b2f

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
      WitegNumericInstructions.expand (packed682 >>> 7))
  let cut := 2 ^ (packed682 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 704 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  let encodedActions := actionCount
  let writeData := fun (values : List Cursor) (complete : Bool) => do
    let data := "{\"session_id\":\"sess-20261214-0559-qx4d\",\"row\":682," ++
      "\"w\":16381,\"e\":53,\"mode\":\"ordinary\",\"position\":504," ++
      "\"packed\":" ++ toString packed682 ++ ",\"cutoff\":" ++ toString cut ++
      ",\"actions\":" ++ toString encodedActions ++ ",\"chunk_fuel\":32," ++
      "\"complete\":" ++ (if complete then "true" else "false") ++
      ",\"cursors\":[" ++ String.intercalate ",\n" (values.map cursorJson) ++ "]}\n"
    IO.FS.writeFile "row682-cursors.json" data
  writeData cursors false
  while !current.1.isEmpty do
    let chunk := cursors.length - 1
    if chunk >= 32 then
      throw <| IO.userError "More than 32 segments; this attempt is incomplete"
    match cachedAdvance WitegSingleExceptions.filter 16381 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
    | some next =>
      current := next
      cursors := cursors ++ [next]
      writeData cursors false
      IO.println ("Generated cursor " ++ toString (chunk + 1) ++
        "; pending=" ++ toString next.1.length ++ "; remaining-code=" ++
        toString next.2)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  writeData cursors true
  IO.println "Wrote row682-cursors.json; all generated values remain untrusted data."
