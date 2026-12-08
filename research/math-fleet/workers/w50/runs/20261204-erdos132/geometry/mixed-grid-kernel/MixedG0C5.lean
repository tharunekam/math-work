import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG0C5
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨101, [108, 0, 1, 33, 0, 9, 1], [127, 119, 127, 109, 119, 127, 127], [5, 9, 33, 65, 40]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG0C5
