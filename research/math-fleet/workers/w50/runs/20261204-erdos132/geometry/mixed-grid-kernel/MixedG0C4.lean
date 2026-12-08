import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG0C4
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨99, [98, 57, 32, 82, 10, 7, 9], [127, 127, 103, 123, 123, 127, 127], [3, 33, 65, 10, 18, 34, 36, 24, 72]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG0C4
