import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C0
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨2145, [34912, 25616, 0, 0, 2, 513, 1, 256, 16512, 4128, 2, 1, 512, 2, 258, 1], [65535, 32639, 45039, 45055, 64507, 65535, 65535, 65021, 24575, 24447, 61423, 65535, 64499, 64767, 65523, 64765], [33, 65, 2049, 32769, 18, 1026, 8194, 16386, 544, 384, 16640, 4608]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C0
