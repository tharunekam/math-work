import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor generator for original E1052 H3 packet row762.
Session: sess-20261214-0559-941d.
Original source: 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
Original Witeg/d425/324f/ced9/f2f3 mathematics and certificates are unchanged.
Adapted from session7a76's accepted Row607 generation method.
Every emitted transition still requires an independent kernel proof.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed685 : Nat :=
  0x3a00ebebadeb6bdfa83abd4f68fa37daefafdfbf6bed018eb5ebfbfbdafef6bed5eae0000e8e8eedfb63e837d5b77aebf6c7fd5b7dea3efb53daeaddeda3b68dfb701d6f5d6f5b01d7d1beb5eb77d1d1d1ddbf6c7d06fab6ef5d7ed8ffab6fbd7df6fbf7ef6f6fbdbdf7df6f5fda80fbeaeb6edaf5ff6ad8f7f575dafafadaedb475b46ed5ddbdbd7778003eda26ededafb6bdb68ed7a02075756dafbfdafb5afb5d6b7f7b1ddebf5eafeff6ddeddef7d5a3b5daef6deafb60f51b1d6d75adaeadd31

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
      WitegNumericInstructions.expand (packed685 >>> 7))
  let cut := 2 ^ (packed685 % 128)
  unless cut == 562949953421312 do
    throw <| IO.userError "Unexpected original cutoff"
  let mut remainingCode := initial.2
  let mut encodedActions := 0
  while remainingCode != 0 do
    encodedActions := encodedActions + 1
    remainingCode := remainingCode / 9
  unless encodedActions == 1085 do
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString encodedActions)
  let mut cursors := [initial]
  let mut current := initial
  let mut chunks := 0
  -- The full worklist terminates generation; instruction exhaustion alone does not.
  while !current.1.isEmpty do
    if chunks ≥ 512 then
      throw <| IO.userError "Generation segment bound reached; no completion"
    match cachedAdvance WitegSingleExceptions.filter 21617 53 .ordinary
        cut 16 current.1 current.2 with
    | none => throw <| IO.userError ("Original segment failed: " ++ toString chunks)
    | some next =>
      current := next
      cursors := cursors ++ [next]
      chunks := chunks + 1
      IO.println ("Generated cursor " ++ toString chunks ++
        "; pending=" ++ toString next.1.length)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Final cursor is not exactly ([], 0)"
  let data := "{\"session_id\":\"sess-20261214-0559-941d\",\"row\":762," ++
    "\"w\":21617,\"e\":53,\"mode\":\"ordinary\",\"position\":716," ++
    "\"packed\":" ++ toString packed685 ++ ",\"cutoff\":" ++ toString cut ++
    ",\"encoded_actions\":" ++ toString encodedActions ++
    ",\"chunk_fuel\":16,\"segments\":" ++ toString chunks ++
    ",\"cursors\":[" ++ String.intercalate ",\n" (cursors.map cursorJson) ++ "]}\n"
  IO.FS.writeFile "row762-cursors.json" data
  IO.println "Wrote row762-cursors.json; these are untrusted generation results."
