import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C5
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨77, [108, 8, 49, 67, 68, 5, 25], [127, 79, 127, 127, 125, 125, 127], [5, 9, 33, 65, 10, 20, 36, 72, 80]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C5
