import CompactPhysicalData
open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation W113.IntegerSchurLift
open W113.PhysicalDataLift W113.OriginalSchurChart
namespace W113.OriginalPhysicalHalf
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000


theorem validity13 : validRow (13:Ray) = true := by decide
theorem pair13_0 : portfolio sites edges rules weight (cap (13:Ray)) (cap (0:Ray)) (pick (13:Ray)) (pick (0:Ray)) = rawGap (13:Ray) (0:Ray) := by decide
theorem pair13_1 : portfolio sites edges rules weight (cap (13:Ray)) (cap (1:Ray)) (pick (13:Ray)) (pick (1:Ray)) = rawGap (13:Ray) (1:Ray) := by decide
theorem pair13_2 : portfolio sites edges rules weight (cap (13:Ray)) (cap (2:Ray)) (pick (13:Ray)) (pick (2:Ray)) = rawGap (13:Ray) (2:Ray) := by decide
theorem pair13_3 : portfolio sites edges rules weight (cap (13:Ray)) (cap (3:Ray)) (pick (13:Ray)) (pick (3:Ray)) = rawGap (13:Ray) (3:Ray) := by decide
theorem pair13_4 : portfolio sites edges rules weight (cap (13:Ray)) (cap (4:Ray)) (pick (13:Ray)) (pick (4:Ray)) = rawGap (13:Ray) (4:Ray) := by decide
theorem pair13_5 : portfolio sites edges rules weight (cap (13:Ray)) (cap (5:Ray)) (pick (13:Ray)) (pick (5:Ray)) = rawGap (13:Ray) (5:Ray) := by decide
theorem pair13_6 : portfolio sites edges rules weight (cap (13:Ray)) (cap (6:Ray)) (pick (13:Ray)) (pick (6:Ray)) = rawGap (13:Ray) (6:Ray) := by decide
theorem pair13_7 : portfolio sites edges rules weight (cap (13:Ray)) (cap (7:Ray)) (pick (13:Ray)) (pick (7:Ray)) = rawGap (13:Ray) (7:Ray) := by decide
theorem pair13_8 : portfolio sites edges rules weight (cap (13:Ray)) (cap (8:Ray)) (pick (13:Ray)) (pick (8:Ray)) = rawGap (13:Ray) (8:Ray) := by decide
theorem pair13_9 : portfolio sites edges rules weight (cap (13:Ray)) (cap (9:Ray)) (pick (13:Ray)) (pick (9:Ray)) = rawGap (13:Ray) (9:Ray) := by decide
theorem pair13_10 : portfolio sites edges rules weight (cap (13:Ray)) (cap (10:Ray)) (pick (13:Ray)) (pick (10:Ray)) = rawGap (13:Ray) (10:Ray) := by decide
theorem pair13_11 : portfolio sites edges rules weight (cap (13:Ray)) (cap (11:Ray)) (pick (13:Ray)) (pick (11:Ray)) = rawGap (13:Ray) (11:Ray) := by decide
theorem pair13_12 : portfolio sites edges rules weight (cap (13:Ray)) (cap (12:Ray)) (pick (13:Ray)) (pick (12:Ray)) = rawGap (13:Ray) (12:Ray) := by decide
theorem pair13_13 : portfolio sites edges rules weight (cap (13:Ray)) (cap (13:Ray)) (pick (13:Ray)) (pick (13:Ray)) = rawGap (13:Ray) (13:Ray) := by decide
#print axioms validity13
#print axioms pair13_13
end W113.OriginalPhysicalHalf
