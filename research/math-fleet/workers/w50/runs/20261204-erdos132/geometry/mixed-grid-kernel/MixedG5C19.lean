import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C19
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨1289, [1352, 16, 0, 385, 2, 0, 1025, 1032, 521, 256, 193], [2047, 1407, 1407, 2047, 1471, 1343, 1487, 1497, 2047, 1801, 2047], [9, 65, 257, 1025, 18, 136, 264, 1088, 1152, 768]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C19
