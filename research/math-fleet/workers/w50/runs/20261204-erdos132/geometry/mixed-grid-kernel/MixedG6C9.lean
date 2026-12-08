import MixedGridCore
namespace Erdos132.MixedGridCore.MixedG6C9
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def data : Case := ⟨135425, [659712, 1024, 8192, 296960, 8192, 0, 1024, 0, 8193, 1024, 578, 8, 1, 276, 0, 8, 0, 1, 8, 1], [1048575, 1048575, 1048575, 523775, 1048575, 1048575, 1048575, 1048575, 1048575, 1040375, 262143, 1048575, 1048575, 261631, 1048575, 1048575, 1048575, 1048575, 1039359, 1039351], [257, 4097, 131073, 524289, 1026, 8196, 2056, 32776, 262152, 8208, 1088, 8448, 1536]⟩
theorem grade : coreExcluded data = true := by decide +kernel
#print axioms grade
end Erdos132.MixedGridCore.MixedG6C9
