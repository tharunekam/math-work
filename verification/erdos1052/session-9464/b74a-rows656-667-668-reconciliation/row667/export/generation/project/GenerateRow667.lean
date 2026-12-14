import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted data generator for original E1052 H3 manifest row 667.
Its output consists only of literal cursors.  Every transition is checked
independently by `decide +kernel` in the generated proof modules.

Session: sess-20261214-0559-b74a.
Frozen source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original module: E1052H3Ced9.Remaining.Ordinary23021.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed667 : Nat :=
  0xfeda00f5fbf57ef57f7ab7fd5fafeae03feb77d134ebdaffbfffeabb6bb7fd6dbdfbfbffefebffed407df576b6dd75d6bab6dd7768eb68c07db68f5fadb6fd6fadbead3adeb471dd5aeff56bb76ed6edbefebfb7783affabdfb68360ebd06f5fd5fff7ffedbeddbdefab476d01bef6d75f6c7b5d6eaeadd32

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
      WitegNumericInstructions.expand (packed667 >>> 7))
  let cut := 2 ^ (packed667 % 128)
  let mut remainingCode := initial.2
  let mut actionCount := 0
  while remainingCode != 0 do
    actionCount := actionCount + 1
    remainingCode := remainingCode / 9
  if actionCount != 691 then
    throw <| IO.userError ("Unexpected action count: " ++ toString actionCount)
  let mut cursors := [initial]
  let mut current := initial
  for chunk in List.range 22 do
    match cachedAdvance WitegSingleExceptions.filter 23021 53 .ordinary
        cut 32 current.1 current.2 with
    | none => throw <| IO.userError ("Segment failed: " ++ toString chunk)
    | some next =>
      if chunk < 21 && next.1.isEmpty then
        throw <| IO.userError ("Unexpected early finish: " ++ toString chunk)
      current := next
      cursors := cursors ++ [next]
      IO.println ("Generated cursor " ++ toString (chunk + 1) ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0559-b74a\",\"row\":667," ++
    "\"w\":23021,\"e\":53,\"mode\":\"ordinary\",\"position\":770," ++
    "\"packed\":" ++ toString packed667 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"actions\":" ++ toString actionCount ++ ",\"chunk_fuel\":32," ++
    "\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row667-cursors.json" data
  IO.println "Wrote row667-cursors.json; all generated values remain untrusted data."
