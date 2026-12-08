import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C3
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨45, [108, 0, 49, 65, 68, 5, 25], [127, 47, 127, 127, 125, 127, 125], [5, 9, 33, 65, 20, 36, 72, 80]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C3
