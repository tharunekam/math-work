import GuardedRows

namespace W40GuardedRows
open W40MaskSolver W40Rules W40Reflection W40Coloring W40Atoms W40PairCheck

def encodedPage (base size : Nat) := ((List.range size).map (fun off => readRow (base+off))).toArray

def Page (base size : Nat) := {xs : Array Nat // encodedPage base size = xs}

theorem page_models (base size : Nat) (p : Page base size) {h : Coloring}
    (pk : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h fixedUnits) (i : Nat) :
    Models (fun n => atomValue h (decode n)) ((p.val[i]?).getD 3) := by
  rw [← p.property]
  simp only [encodedPage,List.getElem?_toArray,List.getElem?_map]
  cases eq : (List.range size)[i]? with
  | none => exact taut _
  | some x => exact row_valid pk hn hu _

end W40GuardedRows
