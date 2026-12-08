import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG2C2
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨4674, [1024, 12864, 0, 4096, 1280, 0, 1026, 0, 16, 2, 81, 0, 10, 2], [16383, 16383, 16383, 8191, 16383, 8191, 16383, 8191, 8191, 16383, 8191, 8191, 16383, 12887], [1025, 66, 514, 4098, 8194, 4104, 272, 1040, 1088]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG2C2
