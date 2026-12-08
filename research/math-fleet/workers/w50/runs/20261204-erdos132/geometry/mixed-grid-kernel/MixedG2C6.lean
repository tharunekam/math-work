import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG2C6
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨10754, [4096, 10752, 1024, 4160, 512, 0, 8, 0, 0, 18, 4, 2, 8201, 4098], [16383, 16383, 16383, 16383, 16383, 16383, 16383, 16383, 16383, 16383, 12287, 16383, 15359, 16383], [4097, 514, 2050, 8194, 1028, 72, 4104, 528, 12288]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG2C6
