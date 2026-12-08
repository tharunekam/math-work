import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C7
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨83, [86, 25, 65, 66, 35, 16, 13], [127, 127, 95, 95, 127, 115, 127], [3, 5, 17, 65, 10, 18, 68, 72, 48]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C7
