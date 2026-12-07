import CompactPhysicalData
open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation W113.IntegerSchurLift
open W113.PhysicalDataLift W113.OriginalSchurChart
namespace W113.OriginalPhysicalHalf
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000


theorem validity5 : validRow (5:Ray) = true := by decide
theorem pair5_0 : portfolio sites edges rules weight (cap (5:Ray)) (cap (0:Ray)) (pick (5:Ray)) (pick (0:Ray)) = rawGap (5:Ray) (0:Ray) := by decide
theorem pair5_1 : portfolio sites edges rules weight (cap (5:Ray)) (cap (1:Ray)) (pick (5:Ray)) (pick (1:Ray)) = rawGap (5:Ray) (1:Ray) := by decide
theorem pair5_2 : portfolio sites edges rules weight (cap (5:Ray)) (cap (2:Ray)) (pick (5:Ray)) (pick (2:Ray)) = rawGap (5:Ray) (2:Ray) := by decide
theorem pair5_3 : portfolio sites edges rules weight (cap (5:Ray)) (cap (3:Ray)) (pick (5:Ray)) (pick (3:Ray)) = rawGap (5:Ray) (3:Ray) := by decide
theorem pair5_4 : portfolio sites edges rules weight (cap (5:Ray)) (cap (4:Ray)) (pick (5:Ray)) (pick (4:Ray)) = rawGap (5:Ray) (4:Ray) := by decide
theorem pair5_5 : portfolio sites edges rules weight (cap (5:Ray)) (cap (5:Ray)) (pick (5:Ray)) (pick (5:Ray)) = rawGap (5:Ray) (5:Ray) := by decide
#print axioms validity5
#print axioms pair5_5
end W113.OriginalPhysicalHalf
