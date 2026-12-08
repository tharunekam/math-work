import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG0C0
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨45, [44, 48, 17, 33, 38, 27], [63, 63, 63, 63, 63, 63], [5, 9, 33, 18, 34, 20, 40, 48]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG0C0
