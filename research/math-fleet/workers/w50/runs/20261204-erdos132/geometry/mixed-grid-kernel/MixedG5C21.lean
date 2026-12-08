import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C21
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨1313, [3360, 64, 1024, 128, 0, 1537, 2, 8, 2049, 2080, 37, 769], [4095, 3583, 1535, 3583, 1535, 4095, 2047, 2047, 4095, 4065, 4095, 3883], [33, 257, 1025, 2049, 66, 1028, 136, 544, 1056, 2304, 2560]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C21
