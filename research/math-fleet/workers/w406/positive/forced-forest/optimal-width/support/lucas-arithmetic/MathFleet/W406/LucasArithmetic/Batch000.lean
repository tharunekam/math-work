module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows0 : List Entry := [
  ⟨3,2,[2]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨59,2,[2,29]⟩]

theorem good0 : rows0.all checks = true := by decide +kernel

#print axioms good0
end MathFleet.W406.LucasScalars
