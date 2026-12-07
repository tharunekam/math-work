import CompactPhysicalData
open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation W113.IntegerSchurLift
open W113.PhysicalDataLift W113.OriginalSchurChart
namespace W113.OriginalPhysicalHalf
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000


theorem validity1 : validRow (1:Ray) = true := by decide
theorem pair1_0 : portfolio sites edges rules weight (cap (1:Ray)) (cap (0:Ray)) (pick (1:Ray)) (pick (0:Ray)) = rawGap (1:Ray) (0:Ray) := by decide
theorem pair1_1 : portfolio sites edges rules weight (cap (1:Ray)) (cap (1:Ray)) (pick (1:Ray)) (pick (1:Ray)) = rawGap (1:Ray) (1:Ray) := by decide
#print axioms validity1
#print axioms pair1_1
end W113.OriginalPhysicalHalf
