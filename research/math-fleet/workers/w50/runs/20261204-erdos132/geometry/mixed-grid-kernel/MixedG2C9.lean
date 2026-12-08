import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG2C9
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨22530, [8192, 22528, 512, 8320, 2048, 512, 1280, 8, 64, 36, 64, 18, 2, 16393, 8194], [32767, 32767, 32767, 32767, 32703, 32767, 32751, 32255, 32767, 32639, 32767, 32767, 32767, 32767, 32767], [8193, 2050, 4098, 16386, 516, 136, 8200, 2064, 544, 320, 1088, 24576]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG2C9
