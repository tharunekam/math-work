import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG2C5
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨10306, [4096, 10304, 1024, 0, 8448, 5120, 4098, 1024, 16, 0, 164, 2, 97, 18], [16383, 16383, 16383, 16255, 15231, 16383, 16383, 12007, 16255, 16383, 16367, 16383, 16255, 16383], [4097, 66, 2050, 8194, 1028, 272, 8208, 1056, 4128, 4160, 1152]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG2C5
