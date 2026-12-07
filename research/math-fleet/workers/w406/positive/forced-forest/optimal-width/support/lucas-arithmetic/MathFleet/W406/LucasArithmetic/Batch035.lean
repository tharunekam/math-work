module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows35 : List Entry := [
  ⟨961567,5,[2,3,43,3727]⟩,
  ⟨994183,3,[2,3,7,23671]⟩,
  ⟨1029859,2,[2,3,37,4639]⟩,
  ⟨1038421,7,[2,2,3,3,3,3,5,641]⟩,
  ⟨1048447,5,[2,3,3,7,53,157]⟩,
  ⟨1048573,2,[2,2,3,3,3,7,19,73]⟩,
  ⟨1071283,3,[2,3,61,2927]⟩,
  ⟨1073411,2,[2,5,13,23,359]⟩,
  ⟨1084067,2,[2,59,9187]⟩,
  ⟨1095239,13,[2,547619]⟩,
  ⟨1107937,5,[2,2,2,2,2,3,3,3847]⟩,
  ⟨1132447,5,[2,3,7,59,457]⟩,
  ⟨1144621,2,[2,2,3,3,5,6359]⟩,
  ⟨1163263,3,[2,3,193877]⟩,
  ⟨1176583,3,[2,3,11,17827]⟩,
  ⟨1236727,3,[2,3,3,127,541]⟩]

theorem good35 : rows35.all checks = true := by decide +kernel

#print axioms good35
end MathFleet.W406.LucasScalars
