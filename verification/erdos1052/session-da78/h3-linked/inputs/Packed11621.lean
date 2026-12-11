import PureNumericDefault

/-! Exact packed Boolean and its semantic consequence for a single registered row. -/
namespace H3Check11621
open WitegForest WitegNumericInstructions

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11621 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by
  decide +kernel

theorem closed : (searchMode 11621 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

#print axioms accepted
#print axioms closed
end H3Check11621
