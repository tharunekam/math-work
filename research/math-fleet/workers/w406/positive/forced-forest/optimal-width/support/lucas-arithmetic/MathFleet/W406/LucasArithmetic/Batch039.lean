module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows39 : List Entry := [
  ⟨4306283,2,[2,37,58193]⟩,
  ⟨4328341,7,[2,2,3,5,72139]⟩,
  ⟨4374803,2,[2,107,20443]⟩,
  ⟨4425571,10,[2,3,3,3,5,37,443]⟩,
  ⟨4431307,2,[2,3,11,67141]⟩,
  ⟨4534471,3,[2,3,3,5,50383]⟩,
  ⟨4534951,14,[2,3,5,5,7,7,617]⟩,
  ⟨4578493,2,[2,2,3,381541]⟩,
  ⟨4600447,5,[2,3,41,18701]⟩,
  ⟨4636663,19,[2,3,23,33599]⟩,
  ⟨4716013,5,[2,2,3,7,23,2441]⟩,
  ⟨4716031,3,[2,3,5,11,31,461]⟩,
  ⟨4791379,2,[2,3,223,3581]⟩,
  ⟨5350231,6,[2,3,3,5,59447]⟩,
  ⟨5469823,3,[2,3,3,3,101293]⟩,
  ⟨5591041,37,[2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,13]⟩]

theorem good39 : rows39.all checks = true := by decide +kernel

#print axioms good39
end MathFleet.W406.LucasScalars
