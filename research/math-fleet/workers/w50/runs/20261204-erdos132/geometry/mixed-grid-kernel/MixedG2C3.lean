import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG2C3
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨9282, [2048, 9280, 0, 8192, 2304, 512, 2050, 0, 16, 32, 2, 81, 0, 10], [16383, 16383, 16383, 16383, 16383, 16383, 16383, 16383, 16383, 14335, 16383, 15871, 16383, 16383], [2049, 66, 1026, 8194, 8200, 272, 2064, 544, 2112]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG2C3
