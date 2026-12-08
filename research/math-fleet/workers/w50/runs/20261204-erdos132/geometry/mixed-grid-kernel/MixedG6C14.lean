import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C14
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨1179681, [1182240, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1], [2097151, 1236079, 1744231, 2091003, 2093049, 2097151, 2091007, 2097145, 2091005, 2095097, 2097151, 1236151, 1744551, 2091001, 2093051, 2097151, 2091001, 2097151, 2091001, 2095101, 2097151], [33, 513, 2049, 131073, 1048577]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C14
