namespace W40DirectCase
open W40Range W40PackedBoard W40Direct W40Cases W40Coloring W40Bridge

def caseIndex (a b : Bool) : Nat := if a then (if b then 0 else 1) else (if b then 2 else 3)
def rows (a b : Bool) (i : Nat) : Option (List Lit) :=
  if (W40Data.get W40Data.cases 4 i).testBit (caseIndex a b) then
    let w := W40Data.get W40Data.wires 48 i
    some (checkedClause (unitsFor a b) (W40Infer.geometry w) w)
  else none

theorem rows_sound (a b : Bool) (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h)
    (hu : W40Rules.UnitsHold h (unitsFor a b)) : Models (rows a b) (denseValue h) := by
  intro i c hget
  unfold rows at hget
  split at hget
  next =>
    cases hget
    apply checkedClause_sound _ _ hp hn hu
  next => contradiction

def runCase (a b : Bool) (t : Tree) : Bool := verify (rows a b) t W40Data.count 25

theorem result (a b : Bool) (t : Tree) (passed : runCase a b t = true) (h : Coloring)
    (hp : Packet h) (h67 : h 6 7 8 = false) (h78 : h 7 8 9 = false)
    (hl : h 5 6 7 = true) (hr : h 8 9 10 = true)
    (ha : h 12 13 14 = a) (hb : (if a then h 10 11 12 else h 6 9 11) = b) : Outcome h := by
  apply Classical.byContradiction
  intro hn
  exact refuted passed (denseValue h) (rows_sound a b h hp hn (unitsFor_hold a b h67 h78 hl hr ha hb))

theorem complete (c1 : runCase true true W40Literal.h1 = true)
    (c2 : runCase true false W40Literal.h2 = true)
    (c3 : runCase false true W40Literal.h3 = true)
    (c4 : runCase false false W40Literal.h4 = true)
    (h : Coloring) (hp : Packet h) (h67 : h 6 7 8 = false) (h78 : h 7 8 9 = false)
    (hl : h 5 6 7 = true) (hr : h 8 9 10 = true) : Outcome h := by
  cases ha : h 12 13 14 with
  | true =>
    cases hb : h 10 11 12 with
    | true => exact result true true _ c1 h hp h67 h78 hl hr ha hb
    | false => exact result true false _ c2 h hp h67 h78 hl hr ha hb
  | false =>
    cases hb : h 6 9 11 with
    | true => exact result false true _ c3 h hp h67 h78 hl hr ha hb
    | false => exact result false false _ c4 h hp h67 h78 hl hr ha hb
end W40DirectCase
