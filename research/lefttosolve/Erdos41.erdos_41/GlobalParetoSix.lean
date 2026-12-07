module
prelude
public import GlobalParetoFrontier

@[expose] public section
namespace Erdos41.GlobalParetoSix
open GlobalParetoFrontier SuffixPareto

set_option maxRecDepth 131072
set_option maxHeartbeats 500000000

def rank6Faces : List (List Nat) := [
  [2,11,26,42,45],
  [1,15,39,42,47],
  [1,17,36,43,47],
  [2,5,14,34,47],
  [1,11,34,40,48],
  [1,4,16,39,49],
  [1,4,15,42,51],
  [1,4,24,35,53],
  [3,4,14,37,53],
  [1,4,14,33,54],
  [1,5,17,31,54],
  [1,7,11,35,54],
  [3,4,13,40,55],
  [5,9,12,34,57],
  [6,16,27,29,57],
  [1,5,12,38,58],
  [1,4,13,40,59],
  [1,4,16,26,59],
  [1,7,11,34,59],
  [1,4,13,33,60],
  [1,4,15,24,60],
  [2,5,14,27,60],
  [1,5,12,32,61],
  [1,7,11,30,62],
  [3,4,13,28,64],
  [1,15,18,23,65],
  [5,8,22,23,65],
  [3,8,22,23,70],
  [1,4,13,32,71],
  [1,6,14,31,71]]

theorem rank6_iff (d : List Nat) (len : d.length=5) :
    Feasible d ↔ ∃ f∈rank6Faces,Below f d :=
  exact_iff 5 rank6Faces (by decide +kernel) (by decide +kernel) d len

end Erdos41.GlobalParetoSix
#print axioms Erdos41.GlobalParetoSix.rank6_iff
