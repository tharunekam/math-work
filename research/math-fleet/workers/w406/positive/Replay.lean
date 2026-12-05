import MathFleet.W406.CatalogueCore

/-! Stream the rows from a compact external table through exactly the evaluator
used by the kernel fixtures. The input uses named terminal and priced forms. -/
open MathFleet.W406.PositiveNat MathFleet.W406.PositiveNative

private def number (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error ("invalid natural number " ++ s)

private def numbers (s : String) : Except String (List Nat) :=
  if s = "-" then pure [] else (s.splitOn ",").mapM number

private def child (s : String) : Except String Child := do
  match s.splitOn "/" with
  | [b,c,d,xs] => return (← number b, ← number c, ← number d, ← numbers xs)
  | _ => throw "invalid child record"

private def checkLine (line : String) : Except String Bool := do
  match line.splitOn " " with
  | ["T",l,c,d,xs] => return terminalRow (← number l) (← number c) (← number d) (← numbers xs)
  | ["P",l,b,c,d,xs,z,h,e,m,r,ns,cs] =>
    let ps : Prices := ⟨← number z, ← number h, ← number e, ← number m, ← number r, ← numbers ns⟩
    let kids ← if cs = "-" then pure [] else (cs.splitOn ";").mapM child
    return pricedRow (← number l) (← number b) (← number c) (← number d) (← numbers xs) ps kids
  | _ => throw "invalid row record"

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "supply exactly one row table")
  let rows ← IO.FS.lines path
  for i in [:rows.size] do
    match checkLine rows[i]! with
    | .error msg => throw (IO.userError s!"row {i}: {msg}")
    | .ok false => throw (IO.userError s!"rejected row {i}")
    | .ok true => pure ()
  IO.println s!"Lean accepted {rows.size} ordered positive or terminal rows."
  return 0
