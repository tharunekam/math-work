import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C3
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨8337, [8336, 8, 2048, 2, 1025, 256, 1024, 1, 32, 0, 4176, 4, 1024, 1], [16383, 16383, 16383, 14335, 16383, 16383, 14335, 16383, 16383, 16383, 16383, 12215, 14335, 16383], [17, 129, 8193, 10, 2052, 1040, 288, 1088, 5120]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C3
