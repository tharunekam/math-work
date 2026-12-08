import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG2C7
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨11266, [4096, 11328, 0, 4224, 1024, 0, 2, 8, 0, 0, 18, 2, 8201, 4098], [16383, 16383, 16319, 16383, 16319, 16383, 11371, 16319, 16319, 16319, 16383, 16383, 16319, 16383], [4097, 66, 1026, 2050, 8194, 136, 4104, 1040, 12288]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG2C7
