module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows8 : List Entry := [
  ⟨809,3,[2,2,2,101]⟩,
  ⟨811,3,[2,3,3,3,3,5]⟩,
  ⟨821,2,[2,2,5,41]⟩,
  ⟨823,3,[2,3,137]⟩,
  ⟨827,2,[2,7,59]⟩,
  ⟨829,2,[2,2,3,3,23]⟩,
  ⟨853,2,[2,2,3,71]⟩,
  ⟨859,2,[2,3,11,13]⟩,
  ⟨863,5,[2,431]⟩,
  ⟨881,3,[2,2,2,2,5,11]⟩,
  ⟨911,17,[2,5,7,13]⟩,
  ⟨929,3,[2,2,2,2,2,29]⟩,
  ⟨937,5,[2,2,2,3,3,13]⟩,
  ⟨977,3,[2,2,2,2,61]⟩,
  ⟨1013,3,[2,2,11,23]⟩,
  ⟨1019,2,[2,509]⟩]

theorem good8 : rows8.all checks = true := by decide +kernel

#print axioms good8
end MathFleet.W406.LucasScalars
