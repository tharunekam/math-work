import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C5
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨16929, [49696, 256, 10240, 1024, 0, 1025, 0, 256, 130, 1, 40, 4, 0, 4, 1, 1], [65535, 65455, 32639, 61359, 63477, 65535, 65525, 64507, 24575, 65535, 24447, 61423, 63479, 64255, 65535, 64251], [33, 513, 16385, 32769, 258, 2052, 8196, 1032, 1056, 384]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C5
