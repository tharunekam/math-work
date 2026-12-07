module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows26 : List Entry := [
  ⟨39443,2,[2,13,37,41]⟩,
  ⟨39541,2,[2,2,3,5,659]⟩,
  ⟨39989,2,[2,2,13,769]⟩,
  ⟨40813,2,[2,2,3,19,179]⟩,
  ⟨41521,22,[2,2,2,2,3,5,173]⟩,
  ⟨42709,6,[2,2,3,3559]⟩,
  ⟨43691,6,[2,5,17,257]⟩,
  ⟨46237,2,[2,2,3,3853]⟩,
  ⟨46649,15,[2,2,2,7,7,7,17]⟩,
  ⟨47491,2,[2,3,5,1583]⟩,
  ⟨48157,5,[2,2,3,4013]⟩,
  ⟨48479,7,[2,24239]⟩,
  ⟨48593,3,[2,2,2,2,3037]⟩,
  ⟨48673,15,[2,2,2,2,2,3,3,13,13]⟩,
  ⟨48847,3,[2,3,7,1163]⟩,
  ⟨49741,2,[2,2,3,5,829]⟩]

theorem good26 : rows26.all checks = true := by decide +kernel

#print axioms good26
end MathFleet.W406.LucasScalars
