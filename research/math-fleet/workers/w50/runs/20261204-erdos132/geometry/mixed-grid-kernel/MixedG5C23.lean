import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C23
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨2577, [2704, 32, 8, 4, 769, 2, 0, 2049, 2064, 1041, 512, 385], [4095, 2815, 2815, 3711, 4095, 3711, 2687, 2967, 2961, 4095, 3641, 4095], [17, 129, 513, 2049, 34, 12, 272, 528, 2176, 2304, 1536]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C23
