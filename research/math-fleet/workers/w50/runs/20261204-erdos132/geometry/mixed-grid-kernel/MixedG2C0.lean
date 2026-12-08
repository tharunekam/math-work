import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG2C0
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨338, [0, 368, 0, 0, 2, 2, 2, 0, 2], [511, 511, 511, 511, 511, 383, 511, 479, 511], [18, 34, 66, 258]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG2C0
