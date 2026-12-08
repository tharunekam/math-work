import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C9
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨89, [216, 64, 0, 97, 129, 136, 11, 49], [255, 95, 95, 255, 255, 249, 255, 249], [9, 17, 65, 129, 66, 40, 72, 144, 160]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C9
