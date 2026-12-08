import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C2
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨2321, [2320, 264, 1024, 2, 513, 64, 32, 0, 3, 16, 4, 1], [4095, 4095, 4095, 3071, 4095, 4095, 4095, 4095, 4095, 4095, 4087, 4095], [17, 257, 2049, 10, 258, 1028, 528, 96]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C2
