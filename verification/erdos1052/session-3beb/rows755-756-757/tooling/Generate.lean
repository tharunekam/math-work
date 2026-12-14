import lemmas.H3SegmentedF2f3.Adapter

/-!
Untrusted witness generation for exact original finite-H3 residual rows.
Original search and certificates retain Witeg/d425/324f/ced9 credits.
Exact residual/cached adapter: sess-20261211-2242-f2f3.
Literal checkpoint emitter: sess-20261214-0600-3beb.
Generated literals are only candidates until checked by Lean's kernel.
-/

open WitegForest H3ResidualF2f3 H3SegmentedF2f3

def renderNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

def renderState (s : State) : String :=
  "⟨" ++ toString s.lower ++ ", " ++ renderNatList s.tags ++ ", ⟨" ++
    toString s.ratio.num ++ ", " ++ toString s.ratio.den ++ "⟩⟩"

def renderItem (x : Item) : String :=
  "(" ++ toString x.1 ++ ", " ++
    (match x.2 with | none => "none" | some s => "some " ++ renderState s) ++ ")"

def renderCursor (x : Cursor) : String :=
  "([" ++ String.intercalate ", " (x.1.map renderItem) ++ "], " ++ toString x.2 ++ ")"

def emit (base cut chunk : Nat) (mode : Mode) : Nat → Nat → Cursor → IO Unit
  | 0, _, _ => throw (IO.userError "checkpoint limit exceeded")
  | fuel + 1, index, cursor => do
    IO.println ("CURSOR\t" ++ toString index ++ "\t" ++ renderCursor cursor)
    if cursor.1.isEmpty then
      if cursor.2 == 0 then
        IO.println ("DONE\t" ++ toString index)
      else
        throw (IO.userError "empty worklist has nonzero residual code")
    else
      match cachedAdvance WitegSingleExceptions.filter base 53 mode cut chunk cursor.1 cursor.2 with
      | none => throw (IO.userError ("original advance failed at segment " ++ toString index))
      | some next => emit base cut chunk mode fuel (index + 1) next

def main (args : List String) : IO Unit := do
  match args with
  | [baseText, cellText, modeText, chunkText] =>
    let some base := baseText.toNat? | throw (IO.userError "invalid decimal base")
    let some cell := cellText.toNat? | throw (IO.userError "invalid decimal certificate")
    let some chunk := chunkText.toNat? | throw (IO.userError "invalid chunk")
    if chunk == 0 then throw (IO.userError "chunk must be positive")
    let mode ← match modeText with
      | "ordinary" => pure Mode.ordinary
      | "sixHoles" => pure Mode.sixHoles
      | _ => throw (IO.userError "unsupported mode")
    let start : Cursor := ([(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)],
      WitegNumericInstructions.expand (cell >>> 7))
    emit base (2 ^ (cell % 128)) chunk mode 10000 0 start
  | _ => throw (IO.userError "usage: Generate.lean BASE CERTIFICATE_DECIMAL MODE CHUNK")
