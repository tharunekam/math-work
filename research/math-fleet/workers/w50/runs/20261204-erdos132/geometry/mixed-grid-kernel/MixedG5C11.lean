import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C11
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨153, [152, 48, 8, 133, 35, 18, 0, 9], [255, 187, 221, 255, 255, 251, 253, 255], [9, 17, 129, 18, 34, 12, 136, 48]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C11
