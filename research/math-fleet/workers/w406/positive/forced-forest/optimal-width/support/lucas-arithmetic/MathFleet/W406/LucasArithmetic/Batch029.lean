module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows29 : List Entry := [
  ⟨90127,3,[2,3,3,3,1669]⟩,
  ⟨94513,5,[2,2,2,2,3,11,179]⟩,
  ⟨96959,7,[2,48479]⟩,
  ⟨97687,5,[2,3,3,3,3,3,3,67]⟩,
  ⟨101293,2,[2,2,3,23,367]⟩,
  ⟨104087,5,[2,71,733]⟩,
  ⟨107453,2,[2,2,26863]⟩,
  ⟨108751,3,[2,3,5,5,5,5,29]⟩,
  ⟨117259,2,[2,3,19543]⟩,
  ⟨121577,5,[2,2,2,7,13,167]⟩,
  ⟨124139,2,[2,7,8867]⟩,
  ⟨127271,7,[2,5,11,13,89]⟩,
  ⟨128341,2,[2,2,3,3,5,23,31]⟩,
  ⟨128351,11,[2,5,5,17,151]⟩,
  ⟨129629,3,[2,2,23,1409]⟩,
  ⟨130261,7,[2,2,3,5,13,167]⟩]

theorem good29 : rows29.all checks = true := by decide +kernel

#print axioms good29
end MathFleet.W406.LucasScalars
