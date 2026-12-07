import CompactPhysicalData
open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation W113.IntegerSchurLift
open W113.PhysicalDataLift W113.OriginalSchurChart
namespace W113.OriginalPhysicalHalf
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000


theorem validity2 : validRow (2:Ray) = true := by decide
theorem pair2_0 : portfolio sites edges rules weight (cap (2:Ray)) (cap (0:Ray)) (pick (2:Ray)) (pick (0:Ray)) = rawGap (2:Ray) (0:Ray) := by decide
theorem pair2_1 : portfolio sites edges rules weight (cap (2:Ray)) (cap (1:Ray)) (pick (2:Ray)) (pick (1:Ray)) = rawGap (2:Ray) (1:Ray) := by decide
theorem pair2_2 : portfolio sites edges rules weight (cap (2:Ray)) (cap (2:Ray)) (pick (2:Ray)) (pick (2:Ray)) = rawGap (2:Ray) (2:Ray) := by decide
#print axioms validity2
#print axioms pair2_2
end W113.OriginalPhysicalHalf
