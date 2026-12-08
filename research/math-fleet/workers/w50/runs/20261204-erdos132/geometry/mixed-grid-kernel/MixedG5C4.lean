import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG5C4
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨57, [56, 32, 0, 33, 1, 11], [63, 63, 63, 63, 63, 63], [9, 17, 33, 34, 40]⟩
theorem grade : eightEdges data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG5C4
