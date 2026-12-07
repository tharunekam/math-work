module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows45 : List Entry := [
  ⟨26663183,5,[2,7,13,43,3407]⟩,
  ⟨26726911,3,[2,3,5,7,127271]⟩,
  ⟨27286201,7,[2,2,2,3,3,3,5,5,31,163]⟩,
  ⟨27770779,2,[2,3,3,7,220403]⟩,
  ⟨28361261,7,[2,2,5,1418063]⟩,
  ⟨31981567,3,[2,3,911,5851]⟩,
  ⟨32344453,5,[2,2,3,3,7,128351]⟩,
  ⟨33292033,5,[2,2,2,2,2,2,2,2,3,67,647]⟩,
  ⟨33425957,2,[2,2,8356489]⟩,
  ⟨33548287,3,[2,3,137,40813]⟩,
  ⟨33554167,3,[2,3,239,23399]⟩,
  ⟨35077927,3,[2,3,13,31,89,163]⟩,
  ⟨36238303,3,[2,3,3,599,3361]⟩,
  ⟨36803071,3,[2,3,3,5,408923]⟩,
  ⟨37224163,3,[2,3,3,59,35051]⟩,
  ⟨40048901,2,[2,2,5,5,31,12919]⟩]

theorem good45 : rows45.all checks = true := by decide +kernel

#print axioms good45
end MathFleet.W406.LucasScalars
