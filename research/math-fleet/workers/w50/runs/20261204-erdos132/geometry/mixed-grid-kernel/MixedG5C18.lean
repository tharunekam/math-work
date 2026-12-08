import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C18
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨1073, [1200, 0, 256, 32, 193, 1033, 1040, 17, 4, 0, 97], [2047, 1975, 1975, 1081, 2047, 2047, 1521, 1271, 1911, 1847, 2047], [17, 33, 129, 1025, 260, 40, 80, 144, 1056, 1088]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C18
