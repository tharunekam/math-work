import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C1
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨2313, [2312, 64, 768, 1, 0, 1024, 2, 2048, 5, 4, 32, 129], [4095, 4095, 4095, 4095, 4095, 4095, 3583, 4095, 4095, 4031, 4095, 4095], [9, 257, 2049, 66, 260, 516, 1056, 2176]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C1
