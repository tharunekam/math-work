import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG2C4
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨9730, [2048, 9728, 2112, 768, 0, 64, 4132, 0, 8, 10, 2, 8197, 64, 2050], [16383, 16383, 16383, 12223, 12287, 16383, 16375, 16383, 12287, 16383, 16383, 12287, 14055, 16383], [2049, 514, 1026, 8194, 68, 2052, 264, 520, 96, 4160, 10240]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG2C4
