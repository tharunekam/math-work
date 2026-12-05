import BoardLink
import ReflectedBoard191
namespace W40ExactBoard191
open W40PairData W40Coloring W40Reflection W40ReflectBoard
def domain : Array Nat := #[0,105,198,274,276,295,297,340,352,359,381,455,456,504,505,525,526,530,533,540,543,544,550,556,559,806,807,998,999]
def ids : List Nat := [14003,14308,15946,17976,18872,18876,18882,24275,26316,26472,26935,33751,33799,33824,35682,35695,35702,35747]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem row_match : aligned domain ReflectedBoard191.formula (cube 26) (cube 263) ids = true := by decide +kernel
theorem actual {h : Coloring} (left : Holds h (cube 26)) (right : Holds (mirror h) (cube 263)) : Target h :=
  W40ReflectBoard.target domain ReflectedBoard191.formula row_match ReflectedBoard191.impossible left right
end W40ExactBoard191
#print axioms W40ExactBoard191.actual
