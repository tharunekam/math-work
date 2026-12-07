module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows6 : List Entry := [
  ⟨557,2,[2,2,139]⟩,
  ⟨563,2,[2,281]⟩,
  ⟨569,3,[2,2,2,71]⟩,
  ⟨571,3,[2,3,5,19]⟩,
  ⟨577,5,[2,2,2,2,2,2,3,3]⟩,
  ⟨587,2,[2,293]⟩,
  ⟨593,3,[2,2,2,2,37]⟩,
  ⟨599,7,[2,13,23]⟩,
  ⟨601,7,[2,2,2,3,5,5]⟩,
  ⟨607,3,[2,3,101]⟩,
  ⟨613,2,[2,2,3,3,17]⟩,
  ⟨617,3,[2,2,2,7,11]⟩,
  ⟨641,3,[2,2,2,2,2,2,2,5]⟩,
  ⟨647,5,[2,17,19]⟩,
  ⟨653,2,[2,2,163]⟩,
  ⟨659,2,[2,7,47]⟩]

theorem good6 : rows6.all checks = true := by decide +kernel

#print axioms good6
end MathFleet.W406.LucasScalars
