import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG1C0
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨57, [56, 0, 0, 1, 1, 1], [63, 63, 63, 63, 63, 63], [9, 17, 33]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG1C0
