import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C8
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨131345, [1179920, 561156, 2, 0, 2049, 1024, 0, 2048, 1, 1024, 524832, 8336, 2, 2048, 0, 2, 0, 1, 0, 1026, 1], [2097151, 1048063, 2093055, 2093055, 2097151, 2093055, 2097151, 2093055, 2097151, 2095101, 1015807, 1015295, 1744723, 2093055, 2093055, 2094079, 2093055, 2097151, 2093055, 2097151, 2094077], [17, 257, 131073, 1048577, 6, 4098, 32770, 524290, 2064, 1056, 2176, 1536, 525312, 10240]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C8
