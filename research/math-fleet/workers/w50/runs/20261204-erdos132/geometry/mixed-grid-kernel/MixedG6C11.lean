import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C11
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨1049121, [1184288, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1], [2097151, 1416871, 1367599, 2095101, 2091001, 2097151, 2091001, 2093051, 2091001, 2097151, 2097151, 1744551, 1621551, 2095097, 2091005, 2097151, 2091003, 2093049, 2091007, 2097145, 2097151], [33, 513, 4097, 131073, 1048577]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C11
