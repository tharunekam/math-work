import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C24
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨2625, [2640, 256, 64, 32, 641, 8, 2053, 2064, 2, 17, 0, 193], [4095, 3967, 3951, 3967, 2779, 4079, 4095, 2801, 3951, 4095, 3951, 4095], [17, 65, 513, 2049, 258, 68, 40, 144, 528, 2112, 2176]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C24
