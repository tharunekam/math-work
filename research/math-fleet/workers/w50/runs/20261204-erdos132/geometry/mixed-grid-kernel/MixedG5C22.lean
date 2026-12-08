import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C22
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨2097, [2224, 256, 512, 32, 193, 2057, 2064, 17, 2, 4, 0, 97], [4095, 4023, 4023, 2873, 4095, 4095, 2289, 2295, 3903, 3903, 3895, 4095], [17, 33, 129, 2049, 258, 516, 40, 80, 144, 2080, 2112]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C22
