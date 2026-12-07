import CompactPhysicalData
open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation W113.IntegerSchurLift
open W113.PhysicalDataLift W113.OriginalSchurChart
namespace W113.OriginalPhysicalHalf
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000


theorem validity14 : validRow (14:Ray) = true := by decide
theorem pair14_0 : portfolio sites edges rules weight (cap (14:Ray)) (cap (0:Ray)) (pick (14:Ray)) (pick (0:Ray)) = rawGap (14:Ray) (0:Ray) := by decide
theorem pair14_1 : portfolio sites edges rules weight (cap (14:Ray)) (cap (1:Ray)) (pick (14:Ray)) (pick (1:Ray)) = rawGap (14:Ray) (1:Ray) := by decide
theorem pair14_2 : portfolio sites edges rules weight (cap (14:Ray)) (cap (2:Ray)) (pick (14:Ray)) (pick (2:Ray)) = rawGap (14:Ray) (2:Ray) := by decide
theorem pair14_3 : portfolio sites edges rules weight (cap (14:Ray)) (cap (3:Ray)) (pick (14:Ray)) (pick (3:Ray)) = rawGap (14:Ray) (3:Ray) := by decide
theorem pair14_4 : portfolio sites edges rules weight (cap (14:Ray)) (cap (4:Ray)) (pick (14:Ray)) (pick (4:Ray)) = rawGap (14:Ray) (4:Ray) := by decide
theorem pair14_5 : portfolio sites edges rules weight (cap (14:Ray)) (cap (5:Ray)) (pick (14:Ray)) (pick (5:Ray)) = rawGap (14:Ray) (5:Ray) := by decide
theorem pair14_6 : portfolio sites edges rules weight (cap (14:Ray)) (cap (6:Ray)) (pick (14:Ray)) (pick (6:Ray)) = rawGap (14:Ray) (6:Ray) := by decide
theorem pair14_7 : portfolio sites edges rules weight (cap (14:Ray)) (cap (7:Ray)) (pick (14:Ray)) (pick (7:Ray)) = rawGap (14:Ray) (7:Ray) := by decide
theorem pair14_8 : portfolio sites edges rules weight (cap (14:Ray)) (cap (8:Ray)) (pick (14:Ray)) (pick (8:Ray)) = rawGap (14:Ray) (8:Ray) := by decide
theorem pair14_9 : portfolio sites edges rules weight (cap (14:Ray)) (cap (9:Ray)) (pick (14:Ray)) (pick (9:Ray)) = rawGap (14:Ray) (9:Ray) := by decide
theorem pair14_10 : portfolio sites edges rules weight (cap (14:Ray)) (cap (10:Ray)) (pick (14:Ray)) (pick (10:Ray)) = rawGap (14:Ray) (10:Ray) := by decide
theorem pair14_11 : portfolio sites edges rules weight (cap (14:Ray)) (cap (11:Ray)) (pick (14:Ray)) (pick (11:Ray)) = rawGap (14:Ray) (11:Ray) := by decide
theorem pair14_12 : portfolio sites edges rules weight (cap (14:Ray)) (cap (12:Ray)) (pick (14:Ray)) (pick (12:Ray)) = rawGap (14:Ray) (12:Ray) := by decide
theorem pair14_13 : portfolio sites edges rules weight (cap (14:Ray)) (cap (13:Ray)) (pick (14:Ray)) (pick (13:Ray)) = rawGap (14:Ray) (13:Ray) := by decide
theorem pair14_14 : portfolio sites edges rules weight (cap (14:Ray)) (cap (14:Ray)) (pick (14:Ray)) (pick (14:Ray)) = rawGap (14:Ray) (14:Ray) := by decide
#print axioms validity14
#print axioms pair14_14
end W113.OriginalPhysicalHalf
