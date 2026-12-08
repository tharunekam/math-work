import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG0C6
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨153, [152, 32, 192, 65, 129, 2, 140, 85], [255, 251, 253, 255, 255, 191, 223, 255], [9, 17, 129, 34, 68, 132, 72, 144, 192]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG0C6
