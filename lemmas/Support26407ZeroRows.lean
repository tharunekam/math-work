prelude
import Support26407ZeroX0
import Support26407ZeroY0
import Support26407ZeroY1
import Support26407ZeroY2
import Support26407ZeroY3
import Support26407ZeroY4
import Support26407ZeroY5
import Support26407ZeroY6
import Support26407ZeroY7
import Support26407ZeroY8

namespace Support26407ZeroRows
open Support26407ZeroValues Support26407ZeroCheck Support26407DirectMasks

def table : Arm → List Row
  | .x => Support26407ZeroX0.rows
  | .y => Support26407ZeroY0.rows ++ Support26407ZeroY1.rows ++ Support26407ZeroY2.rows ++ Support26407ZeroY3.rows ++ Support26407ZeroY4.rows ++ Support26407ZeroY5.rows ++ Support26407ZeroY6.rows ++ Support26407ZeroY7.rows ++ Support26407ZeroY8.rows

theorem checked (a : Arm) (r : Row) (hr : r ∈ table a) : valid a r = true := by
  apply List.all_eq_true.mp _ r hr
  cases a with
  | x => exact Support26407ZeroX0.checked
  | y => simp only [table, List.all_append,Support26407ZeroY0.checked,Support26407ZeroY1.checked,Support26407ZeroY2.checked,Support26407ZeroY3.checked,Support26407ZeroY4.checked,Support26407ZeroY5.checked,Support26407ZeroY6.checked,Support26407ZeroY7.checked,Support26407ZeroY8.checked,Bool.and_true]

def excluded : Arm → List Nat
  | .x => [0,2,4,16]
  | .y => [0,1,2,3,4,5,6,8,9,10,12,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52,54,56,58]

theorem labels (a : Arm) : (table a).map Row.mask = excluded a := by cases a <;> decide +kernel

#print axioms checked
#print axioms labels
end Support26407ZeroRows
