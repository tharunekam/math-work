import ResidualSixRange4d7f
import ResidualFiveSlices5911

/-! Exact residual search for a contiguous interval of binary exponents. -/

namespace ResidualEffectiveBound

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem step0 : rangeSlice5911 (sixSlice4d7f 31 5) 0 8 = [] := by
  decide +kernel

theorem sixNumerator31At0 : rangeSlice5911 (sixSlice4d7f 31 5) 0 8 = [] :=
  step0

end ResidualEffectiveBound
