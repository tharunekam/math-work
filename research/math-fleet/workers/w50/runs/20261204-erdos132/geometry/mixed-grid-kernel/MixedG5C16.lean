import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C16
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨673, [672, 64, 32, 16, 8, 517, 2, 1, 0, 33], [1023, 1023, 1023, 1023, 1023, 1023, 1023, 1023, 1023, 1023], [33, 129, 513, 66, 36, 24, 544]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C16
