module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows25 : List Entry := [
  ⟨31231,6,[2,3,3,5,347]⟩,
  ⟨31469,2,[2,2,7867]⟩,
  ⟨31649,3,[2,2,2,2,2,23,43]⟩,
  ⟨32321,6,[2,2,2,2,2,2,5,101]⟩,
  ⟨33599,11,[2,107,157]⟩,
  ⟨34123,2,[2,3,11,11,47]⟩,
  ⟨34141,2,[2,2,3,5,569]⟩,
  ⟨34301,3,[2,2,5,5,7,7,7]⟩,
  ⟨35051,2,[2,5,5,701]⟩,
  ⟨36007,3,[2,3,17,353]⟩,
  ⟨36067,5,[2,3,6011]⟩,
  ⟨36973,2,[2,2,3,3,13,79]⟩,
  ⟨37321,23,[2,2,2,3,5,311]⟩,
  ⟨37441,17,[2,2,2,2,2,2,3,3,5,13]⟩,
  ⟨37663,3,[2,3,6277]⟩,
  ⟨38447,5,[2,47,409]⟩]

theorem good25 : rows25.all checks = true := by decide +kernel

#print axioms good25
end MathFleet.W406.LucasScalars
