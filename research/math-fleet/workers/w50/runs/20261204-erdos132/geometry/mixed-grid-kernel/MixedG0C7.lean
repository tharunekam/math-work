import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG0C7
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨153, [408, 0, 192, 65, 129, 0, 140, 85, 1], [511, 191, 255, 511, 511, 191, 221, 511, 409], [9, 17, 129, 257, 68, 132, 72, 144, 192]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG0C7
