import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG0C2
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨77, [76, 80, 17, 97, 70, 8, 27], [127, 95, 127, 127, 95, 109, 127], [5, 9, 65, 18, 66, 20, 40, 72, 80]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG0C2
