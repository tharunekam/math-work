prelude
import Support26407FirstX0
import Support26407FirstY0
import Support26407FirstY1
import Support26407FirstY2
import Support26407FirstY3

namespace Support26407FirstRows
open Support26407FirstValues Support26407FirstCheck Support26407DirectMasks

def table : Arm → List Row
  | .x => Support26407FirstX0.rows
  | .y => Support26407FirstY0.rows ++ Support26407FirstY1.rows ++ Support26407FirstY2.rows ++ Support26407FirstY3.rows

theorem checked (a : Arm) (r : Row) (hr : r ∈ table a) : valid a r = true := by
  apply List.all_eq_true.mp _ r hr
  cases a with
  | x => exact Support26407FirstX0.checked
  | y => simp only [table,List.all_append,Support26407FirstY0.checked,Support26407FirstY1.checked,Support26407FirstY2.checked,Support26407FirstY3.checked,Bool.and_true]

def excluded : Arm → List Nat
  | .x => [18,20]
  | .y => [7,11,13,46,51,53,57,60]

theorem labels (a : Arm) : (table a).map (fun r => r.mask) = excluded a := by cases a <;> decide +kernel

#print axioms checked
#print axioms labels
end Support26407FirstRows
