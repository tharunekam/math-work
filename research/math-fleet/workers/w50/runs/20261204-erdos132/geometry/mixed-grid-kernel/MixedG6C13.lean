import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C13
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨1114369, [1118976, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1], [2097151, 1441279, 1572223, 1965439, 1441663, 2096511, 1441791, 2035651, 2097151, 2050001, 2097151, 1572351, 1441151, 1441151, 1965951, 1441151, 2097151, 2035621, 2097151, 2049961, 2097151], [257, 513, 4097, 65537, 1048577]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C13
