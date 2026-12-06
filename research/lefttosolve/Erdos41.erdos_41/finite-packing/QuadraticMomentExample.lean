import SparseTripleSort

namespace Erdos41.QuadraticMomentExample

/-- Seed 0,1,4,14 and all 25 quadratic-field moment points at p=5. -/
def row : List Nat := [0,1,4,14,956,77437,163479,235178,292540,16143046,17428896,18370498,19661099,20583696,32280311,33647406,34641620,35645417,36658806,48412856,49564821,50702417,51849620,53006421,64540561,65754651,66983099,67843498,69052851]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b3 : PrefixTransplant.B3 (fun x => x∈row) :=
  SparseTripleSort.sound row (by decide +kernel)

#print axioms Erdos41.QuadraticMomentExample.b3

end Erdos41.QuadraticMomentExample
