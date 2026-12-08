import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C17
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨801, [800, 64, 512, 128, 0, 513, 2, 8, 1, 37], [1023, 1023, 1023, 1023, 1023, 1023, 1023, 1023, 1023, 1023], [33, 257, 513, 66, 516, 136, 544]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C17
