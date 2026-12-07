import CompactPhysicalData
open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation W113.IntegerSchurLift
open W113.PhysicalDataLift W113.OriginalSchurChart
namespace W113.OriginalPhysicalHalf
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000


theorem validity0 : validRow (0:Ray) = true := by decide
theorem pair0_0 : portfolio sites edges rules weight (cap (0:Ray)) (cap (0:Ray)) (pick (0:Ray)) (pick (0:Ray)) = rawGap (0:Ray) (0:Ray) := by decide
#print axioms validity0
#print axioms pair0_0
end W113.OriginalPhysicalHalf
