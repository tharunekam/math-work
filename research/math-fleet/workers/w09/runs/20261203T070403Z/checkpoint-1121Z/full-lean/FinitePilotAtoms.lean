import FiniteGridSegments
namespace MO121687.FiniteGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem segment_2_55 : checkSegments 2 55 (upperDim 55) (lowerDim 2 55) (segments 2 55)=true := by decide +kernel
#print axioms segment_2_55
theorem segment_39_55 : checkSegments 39 55 (upperDim 55) (lowerDim 39 55) (segments 39 55)=true := by decide +kernel
#print axioms segment_39_55
end MO121687.FiniteGrid
