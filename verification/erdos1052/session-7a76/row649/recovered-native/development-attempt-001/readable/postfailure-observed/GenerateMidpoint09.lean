import lemmas.E1052Session7a76.Row649.Cursors

/-! Untrusted midpoint data only. Its two exact transitions are checked
separately with `decide +kernel`; native execution supplies no proof. -/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3 E1052Session7a76.Row649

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
  match cachedAdvance WitegSingleExceptions.filter 21997 53 .ordinary
      36028797018963968 16 cursor09.1 cursor09.2 with
  | none => throw <| IO.userError "Midpoint evaluation failed"
  | some middle =>
    IO.FS.writeFile "midpoint09.json" (cursorJson middle ++ "\n")
    IO.println ("Generated untrusted midpoint with " ++ toString middle.1.length ++ " pending states")
