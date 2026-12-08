import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C6
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨34881, [34912, 1024, 640, 256, 0, 1, 1, 4, 8200, 4, 32770, 1, 0, 256, 0, 1025], [65535, 45039, 57311, 45055, 65021, 64251, 65535, 64255, 65375, 61423, 57183, 65535, 65013, 64507, 65525, 65535], [33, 65, 2049, 32769, 1026, 132, 516, 264, 8448, 33792]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C6
