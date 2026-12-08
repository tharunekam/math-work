import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C12
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨169, [172, 8, 49, 131, 132, 5, 0, 25], [255, 235, 189, 255, 189, 255, 235, 255], [5, 9, 33, 129, 10, 20, 36, 136, 144]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C12
