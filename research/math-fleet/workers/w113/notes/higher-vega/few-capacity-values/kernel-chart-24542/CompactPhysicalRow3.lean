import CompactPhysicalData
open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation W113.IntegerSchurLift
open W113.PhysicalDataLift W113.OriginalSchurChart
namespace W113.OriginalPhysicalHalf
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000


theorem validity3 : validRow (3:Ray) = true := by decide
theorem pair3_0 : portfolio sites edges rules weight (cap (3:Ray)) (cap (0:Ray)) (pick (3:Ray)) (pick (0:Ray)) = rawGap (3:Ray) (0:Ray) := by decide
theorem pair3_1 : portfolio sites edges rules weight (cap (3:Ray)) (cap (1:Ray)) (pick (3:Ray)) (pick (1:Ray)) = rawGap (3:Ray) (1:Ray) := by decide
theorem pair3_2 : portfolio sites edges rules weight (cap (3:Ray)) (cap (2:Ray)) (pick (3:Ray)) (pick (2:Ray)) = rawGap (3:Ray) (2:Ray) := by decide
theorem pair3_3 : portfolio sites edges rules weight (cap (3:Ray)) (cap (3:Ray)) (pick (3:Ray)) (pick (3:Ray)) = rawGap (3:Ray) (3:Ray) := by decide
#print axioms validity3
#print axioms pair3_3
end W113.OriginalPhysicalHalf
