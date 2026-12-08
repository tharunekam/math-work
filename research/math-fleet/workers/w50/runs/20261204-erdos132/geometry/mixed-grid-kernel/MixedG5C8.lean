import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C8
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨85, [86, 25, 65, 66, 3, 0, 13], [127, 95, 127, 95, 127, 117, 127], [3, 5, 17, 65, 10, 18, 68, 72]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C8
