import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C7
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨49665, [49696, 0, 0, 5312, 2048, 1, 264, 8, 8256, 1, 8, 32784, 8, 256, 1, 2049], [65535, 65455, 61359, 57311, 64505, 63223, 65529, 63231, 65375, 65535, 61423, 57183, 64507, 63479, 65535, 65535], [33, 513, 16385, 32769, 72, 136, 1032, 4104, 2064, 320, 8448, 34816]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C7
