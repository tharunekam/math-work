import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted full-cursor data generator for original H3 manifest row 705.
Adapted from the authenticated row607 generator.  Every emitted transition
is checked independently by decide +kernel in generated proof modules.
The complete frontier and remaining code are retained through zero-code tails.
Session: sess-20261214-0603-7a76.
Original module: E1052H3Ced9.Remaining.Ordinary21881.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def packed : Nat := 0x3fb68e8f5eba89f5ebd7f57001d1d1daed7aeddd01f5750747476f5ded7aec1f568c7d7d5f7abadeefefbf7ef5beb7ff7f5fff6a00fed758c7abd751bebea3b5d77683ada3b400078ea37eafea301fefbfeffba8c75ebbdfab5dbb7eb1d75b6ef7f5fdbbc1f568fabbf6d0006375d600dd75bfabffefefffb6ef6edef7d5a3b68ebbebaed7dadaef6ded6eaeadd2a
def segmentFuel : Nat := 16
def actionCap : Nat := 4096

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

def cursorListJson (cs : List Cursor) : String :=
  "[" ++ String.intercalate ",\n" (cs.map cursorJson) ++ "]"

def traceJson (encoded actual : Nat) (fuels prefixes : List Nat)
    (cursors terminalProbe : List Cursor) : String :=
  "{\"session_id\":\"sess-20261214-0603-7a76\",\"row\":705," ++
  "\"w\":21881,\"e\":53,\"mode\":\"ordinary\",\"position\":728," ++
  "\"packed\":" ++ toString packed ++
  ",\"cutoff\":" ++ toString (2 ^ (packed % 128)) ++
  ",\"encoded_actions\":" ++ toString encoded ++
  ",\"actual_actions\":" ++ toString actual ++
  ",\"actions\":" ++ toString actual ++
  ",\"zero_code_tail_actions\":" ++ toString (actual - encoded) ++
  ",\"segment_fuel_bound\":" ++ toString segmentFuel ++
  ",\"generation_action_cap\":" ++ toString actionCap ++
  ",\"segment_fuels\":" ++ natListJson fuels ++
  ",\"prefix_actions\":" ++ natListJson prefixes ++
  ",\"cursors\":" ++ cursorListJson cursors ++
  ",\"terminal_probe\":" ++ cursorListJson terminalProbe ++ "}\n"

def main : IO Unit := do
  let initial : Cursor :=
    ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],
      WitegNumericInstructions.expand (packed >>> 7))
  let cut := 2 ^ (packed % 128)
  let mut remainingCode := initial.2
  let mut encodedActions := 0
  while remainingCode != 0 do
    encodedActions := encodedActions + 1
    remainingCode := remainingCode / 9
  if encodedActions != 793 then
    throw <| IO.userError ("Unexpected encoded action count: " ++ toString encodedActions)
  let mut cursors := [initial]
  let mut fuels : List Nat := []
  let mut prefixes := [0]
  let mut current := initial
  let mut actualActions := 0
  let mut terminalProbe : List Cursor := []
  IO.FS.writeFile "row705-progress.json"
    (traceJson encodedActions actualActions fuels prefixes cursors terminalProbe)
  for chunk in List.range (actionCap / segmentFuel) do
    unless current.1.isEmpty do
      match cachedAdvance WitegSingleExceptions.filter 21881 53 .ordinary
          cut segmentFuel current.1 current.2 with
      | none => throw <| IO.userError ("Exact segment evaluation failed: " ++ toString chunk)
      | some next =>
        let mut consumed := segmentFuel
        if next.1.isEmpty then
          unless next.2 == 0 do
            throw <| IO.userError "Empty frontier retains nonzero code"
          -- Measure the genuine last consumption rather than its unused fuel.
          let mut probe := current
          terminalProbe := [current]
          consumed := 0
          for _ in List.range segmentFuel do
            unless probe.1.isEmpty do
              match cachedAdvance WitegSingleExceptions.filter 21881 53 .ordinary
                  cut 1 probe.1 probe.2 with
              | none => throw <| IO.userError "Exact terminal probe failed"
              | some after =>
                probe := after
                consumed := consumed + 1
                terminalProbe := terminalProbe ++ [after]
          unless decide (probe = next) do
            throw <| IO.userError "Terminal probe and complete cursor disagree"
          if consumed == 0 then
            throw <| IO.userError "Terminal segment consumed no actions"
        actualActions := actualActions + consumed
        fuels := fuels ++ [consumed]
        prefixes := prefixes ++ [actualActions]
        current := next
        cursors := cursors ++ [next]
        IO.FS.writeFile "row705-progress.json"
          (traceJson encodedActions actualActions fuels prefixes cursors terminalProbe)
        IO.println ("Generated cursor " ++ toString (chunk + 1) ++
          "; actual actions=" ++ toString actualActions ++
          "; pending=" ++ toString next.1.length ++
          "; remaining code=" ++ toString next.2)
  unless current.1.isEmpty && current.2 == 0 do
    throw <| IO.userError "Action cap reached without the exact terminal cursor ([], 0)"
  if actualActions < encodedActions then
    throw <| IO.userError "Terminal action count is shorter than the encoded sequence"
  IO.FS.writeFile "row705-cursors.json"
    (traceJson encodedActions actualActions fuels prefixes cursors terminalProbe)
  IO.println ("Recorded exact terminal cursor; encoded=" ++ toString encodedActions ++
    "; actual=" ++ toString actualActions ++
    "; zero-code tail=" ++ toString (actualActions - encodedActions))
