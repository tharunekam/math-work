import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C2
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨45, [44, 4, 35, 1, 0, 5], [63, 63, 63, 63, 63, 63], [5, 9, 33, 6, 36]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C2
