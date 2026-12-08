import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C14
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨209, [208, 128, 0, 0, 129, 0, 1, 19], [255, 255, 255, 255, 255, 255, 255, 255], [17, 65, 129, 130, 144]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C14
