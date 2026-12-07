module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows16 : List Entry := [
  ⟨5231,7,[2,5,523]⟩,
  ⟨5261,2,[2,2,5,263]⟩,
  ⟨5279,7,[2,7,13,29]⟩,
  ⟨5309,2,[2,2,1327]⟩,
  ⟨5441,3,[2,2,2,2,2,2,5,17]⟩,
  ⟨5503,3,[2,3,7,131]⟩,
  ⟨5521,11,[2,2,2,2,3,5,23]⟩,
  ⟨5651,2,[2,5,5,113]⟩,
  ⟨5711,19,[2,5,571]⟩,
  ⟨5849,3,[2,2,2,17,43]⟩,
  ⟨5851,2,[2,3,3,5,5,13]⟩,
  ⟨6011,2,[2,5,601]⟩,
  ⟨6113,3,[2,2,2,2,2,191]⟩,
  ⟨6269,2,[2,2,1567]⟩,
  ⟨6277,2,[2,2,3,523]⟩,
  ⟨6299,2,[2,47,67]⟩]

theorem good16 : rows16.all checks = true := by decide +kernel

#print axioms good16
end MathFleet.W406.LucasScalars
