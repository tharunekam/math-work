module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows7 : List Entry := [
  ⟨661,2,[2,2,3,5,11]⟩,
  ⟨673,5,[2,2,2,2,2,3,7]⟩,
  ⟨683,5,[2,11,31]⟩,
  ⟨701,2,[2,2,5,5,7]⟩,
  ⟨709,2,[2,2,3,59]⟩,
  ⟨719,11,[2,359]⟩,
  ⟨727,5,[2,3,11,11]⟩,
  ⟨733,6,[2,2,3,61]⟩,
  ⟨739,3,[2,3,3,41]⟩,
  ⟨743,5,[2,7,53]⟩,
  ⟨751,3,[2,3,5,5,5]⟩,
  ⟨757,2,[2,2,3,3,3,7]⟩,
  ⟨761,6,[2,2,2,5,19]⟩,
  ⟨769,11,[2,2,2,2,2,2,2,2,3]⟩,
  ⟨773,2,[2,2,193]⟩,
  ⟨797,2,[2,2,199]⟩]

theorem good7 : rows7.all checks = true := by decide +kernel

#print axioms good7
end MathFleet.W406.LucasScalars
