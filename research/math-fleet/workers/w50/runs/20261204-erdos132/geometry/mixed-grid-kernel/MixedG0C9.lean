import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG0C9
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨389, [390, 1, 153, 276, 12, 0, 0, 5, 9], [511, 391, 511, 413, 509, 501, 501, 511, 511], [3, 5, 129, 257, 12, 20, 132, 24, 264]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG0C9
