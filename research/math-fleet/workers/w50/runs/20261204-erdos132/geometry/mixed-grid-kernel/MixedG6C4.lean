import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C4
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨10257, [10256, 128, 512, 256, 1, 0, 4096, 2, 9224, 4, 256, 1, 64, 257], [16383, 16383, 16383, 16255, 16383, 16383, 16383, 14839, 16383, 16255, 16255, 16383, 16383, 16383], [17, 2049, 8193, 130, 516, 264, 4160, 1280, 8448]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C4
