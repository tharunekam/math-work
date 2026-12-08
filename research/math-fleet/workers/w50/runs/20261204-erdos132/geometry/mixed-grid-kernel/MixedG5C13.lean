import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C13
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨177, [176, 0, 16, 0, 133, 1, 0, 17], [255, 255, 255, 255, 255, 255, 255, 255], [17, 33, 129, 20, 144]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C13
