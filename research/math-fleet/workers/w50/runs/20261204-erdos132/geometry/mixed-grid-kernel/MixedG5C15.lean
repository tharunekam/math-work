import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C15
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨225, [224, 128, 72, 68, 0, 129, 13, 35], [255, 243, 237, 253, 251, 255, 255, 255], [33, 65, 129, 130, 12, 68, 72, 160]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C15
