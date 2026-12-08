import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG3C0
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨43, [42, 17, 32, 1, 2, 5], [63, 63, 63, 63, 63, 63], [3, 9, 33, 18, 36]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG3C0
