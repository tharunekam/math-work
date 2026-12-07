import CompactPhysicalData
open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation W113.IntegerSchurLift
open W113.PhysicalDataLift W113.OriginalSchurChart
namespace W113.OriginalPhysicalHalf
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000


theorem validity10 : validRow (10:Ray) = true := by decide
theorem pair10_0 : portfolio sites edges rules weight (cap (10:Ray)) (cap (0:Ray)) (pick (10:Ray)) (pick (0:Ray)) = rawGap (10:Ray) (0:Ray) := by decide
theorem pair10_1 : portfolio sites edges rules weight (cap (10:Ray)) (cap (1:Ray)) (pick (10:Ray)) (pick (1:Ray)) = rawGap (10:Ray) (1:Ray) := by decide
theorem pair10_2 : portfolio sites edges rules weight (cap (10:Ray)) (cap (2:Ray)) (pick (10:Ray)) (pick (2:Ray)) = rawGap (10:Ray) (2:Ray) := by decide
theorem pair10_3 : portfolio sites edges rules weight (cap (10:Ray)) (cap (3:Ray)) (pick (10:Ray)) (pick (3:Ray)) = rawGap (10:Ray) (3:Ray) := by decide
theorem pair10_4 : portfolio sites edges rules weight (cap (10:Ray)) (cap (4:Ray)) (pick (10:Ray)) (pick (4:Ray)) = rawGap (10:Ray) (4:Ray) := by decide
theorem pair10_5 : portfolio sites edges rules weight (cap (10:Ray)) (cap (5:Ray)) (pick (10:Ray)) (pick (5:Ray)) = rawGap (10:Ray) (5:Ray) := by decide
theorem pair10_6 : portfolio sites edges rules weight (cap (10:Ray)) (cap (6:Ray)) (pick (10:Ray)) (pick (6:Ray)) = rawGap (10:Ray) (6:Ray) := by decide
theorem pair10_7 : portfolio sites edges rules weight (cap (10:Ray)) (cap (7:Ray)) (pick (10:Ray)) (pick (7:Ray)) = rawGap (10:Ray) (7:Ray) := by decide
theorem pair10_8 : portfolio sites edges rules weight (cap (10:Ray)) (cap (8:Ray)) (pick (10:Ray)) (pick (8:Ray)) = rawGap (10:Ray) (8:Ray) := by decide
theorem pair10_9 : portfolio sites edges rules weight (cap (10:Ray)) (cap (9:Ray)) (pick (10:Ray)) (pick (9:Ray)) = rawGap (10:Ray) (9:Ray) := by decide
theorem pair10_10 : portfolio sites edges rules weight (cap (10:Ray)) (cap (10:Ray)) (pick (10:Ray)) (pick (10:Ray)) = rawGap (10:Ray) (10:Ray) := by decide
#print axioms validity10
#print axioms pair10_10
end W113.OriginalPhysicalHalf
