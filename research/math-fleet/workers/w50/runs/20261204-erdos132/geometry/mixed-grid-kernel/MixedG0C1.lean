import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG0C1
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨51, [50, 29, 42, 6, 3, 5], [63, 63, 63, 63, 63, 63], [3, 17, 33, 6, 10, 18, 12, 36]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG0C1
