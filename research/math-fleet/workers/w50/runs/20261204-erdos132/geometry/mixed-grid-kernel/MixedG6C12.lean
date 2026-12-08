import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C12
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨1052929, [1642752, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1], [2097151, 2096511, 1441791, 1965439, 1441663, 1441279, 1572223, 2004901, 2097151, 1988501, 2097151, 1441151, 2097151, 1441151, 1965951, 1572351, 1441151, 2004931, 2097151, 1988491, 2097151], [257, 4097, 65537, 524289, 1048577]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C12
