import ResidualSixRange4d7f
import ResidualFiveSlices5911

/-! Exact residual search for a contiguous interval of binary exponents. -/

namespace ResidualEffectiveBound

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem step8 : rangeSlice5911 (sixSlice4d7f 31 5) 8 8 = [] := by
  decide +kernel

private theorem step16 : rangeSlice5911 (sixSlice4d7f 31 5) 16 8 = [] := by
  decide +kernel

private theorem step24 : rangeSlice5911 (sixSlice4d7f 31 5) 24 8 = [] := by
  decide +kernel

private theorem step32 : rangeSlice5911 (sixSlice4d7f 31 5) 32 8 = [] := by
  decide +kernel

theorem sixNumerator31At8 : rangeSlice5911 (sixSlice4d7f 31 5) 8 32 = [] :=
  (joinSlices5911 (joinSlices5911 (joinSlices5911 step8 step16) step24) step32)

end ResidualEffectiveBound
