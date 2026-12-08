import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG2C8
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨18562, [4096, 18560, 8704, 256, 16384, 5120, 256, 4098, 72, 4, 32, 2, 161, 4, 18], [32767, 32767, 32751, 32767, 32763, 32767, 32767, 32767, 31743, 32767, 32511, 32767, 32767, 32767, 32767], [4097, 130, 2050, 16386, 516, 8196, 264, 16400, 1056, 4128, 320, 4224]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG2C8
