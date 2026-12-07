module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows4 : List Entry := [
  ⟨317,2,[2,2,79]⟩,
  ⟨331,3,[2,3,5,11]⟩,
  ⟨337,10,[2,2,2,2,3,7]⟩,
  ⟨347,2,[2,173]⟩,
  ⟨349,2,[2,2,3,29]⟩,
  ⟨353,3,[2,2,2,2,2,11]⟩,
  ⟨359,7,[2,179]⟩,
  ⟨367,6,[2,3,61]⟩,
  ⟨373,2,[2,2,3,31]⟩,
  ⟨379,2,[2,3,3,3,7]⟩,
  ⟨383,5,[2,191]⟩,
  ⟨389,2,[2,2,97]⟩,
  ⟨397,5,[2,2,3,3,11]⟩,
  ⟨401,3,[2,2,2,2,5,5]⟩,
  ⟨409,21,[2,2,2,3,17]⟩,
  ⟨421,2,[2,2,3,5,7]⟩]

theorem good4 : rows4.all checks = true := by decide +kernel

#print axioms good4
end MathFleet.W406.LucasScalars
