import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C1
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨29, [28, 0, 17, 1, 5], [31, 31, 31, 31, 31], [5, 9, 17, 20]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C1
