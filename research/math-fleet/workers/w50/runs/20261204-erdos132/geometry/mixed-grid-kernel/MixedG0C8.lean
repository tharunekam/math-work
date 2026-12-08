import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG0C8
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨197, [196, 32, 89, 148, 12, 2, 5, 9], [255, 239, 255, 223, 253, 247, 255, 255], [5, 65, 129, 34, 12, 20, 68, 24, 136]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG0C8
