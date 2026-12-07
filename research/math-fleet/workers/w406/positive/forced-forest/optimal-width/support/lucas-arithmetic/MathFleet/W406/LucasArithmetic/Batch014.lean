module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows14 : List Entry := [
  ⟨3329,3,[2,2,2,2,2,2,2,2,13]⟩,
  ⟨3343,5,[2,3,557]⟩,
  ⟨3361,22,[2,2,2,2,2,3,5,7]⟩,
  ⟨3407,5,[2,13,131]⟩,
  ⟨3499,2,[2,3,11,53]⟩,
  ⟨3511,7,[2,3,3,3,5,13]⟩,
  ⟨3559,3,[2,3,593]⟩,
  ⟨3581,2,[2,2,5,179]⟩,
  ⟨3623,5,[2,1811]⟩,
  ⟨3637,2,[2,2,3,3,101]⟩,
  ⟨3671,13,[2,5,367]⟩,
  ⟨3727,3,[2,3,3,3,3,23]⟩,
  ⟨3739,7,[2,3,7,89]⟩,
  ⟨3803,2,[2,1901]⟩,
  ⟨3823,3,[2,3,7,7,13]⟩,
  ⟨3847,5,[2,3,641]⟩]

theorem good14 : rows14.all checks = true := by decide +kernel

#print axioms good14
end MathFleet.W406.LucasScalars
