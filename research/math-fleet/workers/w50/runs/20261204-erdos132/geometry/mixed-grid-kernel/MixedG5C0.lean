import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C0
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨23, [22, 17, 1, 0, 3], [31, 31, 31, 31, 31], [3, 5, 17, 18]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C0
