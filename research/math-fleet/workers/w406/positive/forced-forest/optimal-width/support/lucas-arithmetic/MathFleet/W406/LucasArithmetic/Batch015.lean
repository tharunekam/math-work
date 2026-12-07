module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows15 : List Entry := [
  ⟨3853,2,[2,2,3,3,107]⟩,
  ⟨4013,2,[2,2,17,59]⟩,
  ⟨4073,3,[2,2,2,509]⟩,
  ⟨4177,5,[2,2,2,2,3,3,29]⟩,
  ⟨4229,2,[2,2,7,151]⟩,
  ⟨4373,2,[2,2,1093]⟩,
  ⟨4409,3,[2,2,2,19,29]⟩,
  ⟨4597,5,[2,2,3,383]⟩,
  ⟨4639,3,[2,3,773]⟩,
  ⟨4733,5,[2,2,7,13,13]⟩,
  ⟨4831,3,[2,3,5,7,23]⟩,
  ⟨4957,2,[2,2,3,7,59]⟩,
  ⟨4999,3,[2,3,7,7,17]⟩,
  ⟨5081,3,[2,2,2,5,127]⟩,
  ⟨5087,5,[2,2543]⟩,
  ⟨5153,5,[2,2,2,2,2,7,23]⟩]

theorem good15 : rows15.all checks = true := by decide +kernel

#print axioms good15
end MathFleet.W406.LucasScalars
