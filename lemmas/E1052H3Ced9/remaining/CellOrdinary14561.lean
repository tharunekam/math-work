import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14561
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[436]? = some 14561 ∧
    ordinaryCells[436]? = some 0x1e3bef5beadbea3dbaf5eb7f7b40075df7bfea3efabada0ea000003fd0757d575b474435b1d1e8eb6b58dbad756eb7683aebfd7fbfffebfffed75dad1b7b7bd777bef7d5d41eda3f57689b5b1bedb5f56ed34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14561 0x1e3bef5beadbea3dbaf5eb7f7b40075df7bfea3efabada0ea000003fd0757d575b474435b1d1e8eb6b58dbad756eb7683aebfd7fbfffebfffed75dad1b7b7bd777bef7d5d41eda3f57689b5b1bedb5f56ed34 = true := by decide +kernel

theorem closed : (searchMode 14561 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14561
