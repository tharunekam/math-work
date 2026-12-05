import NamedColumn
namespace W40ExactColumn191
open W40NamedColumn W40FullPairs W40PairData W40Rules W40Coloring W40Reflection
def ids : List Nat := [14003,14308,15946,17976,18872,18876,18882,24275,26316,26472,26935,33751,33799,33824,35682,35695,35702,35747]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def closed : PLift (verified 191 ids = true) := ⟨by decide +kernel⟩
theorem target {h : Coloring} (a : Holds h (cube (left (record 191)))) (b : Holds (mirror h) (cube (right (record 191)))) : Target h := geometric closed.down a b
end W40ExactColumn191
#print axioms W40ExactColumn191.target
