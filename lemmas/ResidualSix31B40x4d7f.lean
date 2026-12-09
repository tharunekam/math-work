import ResidualSixRange4d7f
import ResidualFiveSlices5911

/-! Exact residual search for a contiguous interval of binary exponents. -/

namespace ResidualEffectiveBound

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem step40 : rangeSlice5911 (sixSlice4d7f 31 5) 40 8 = [] := by
  decide +kernel

private theorem step48 : rangeSlice5911 (sixSlice4d7f 31 5) 48 8 = [] := by
  decide +kernel

private theorem step56 : rangeSlice5911 (sixSlice4d7f 31 5) 56 8 = [] := by
  decide +kernel

private theorem step64 : rangeSlice5911 (sixSlice4d7f 31 5) 64 8 = [] := by
  decide +kernel

theorem sixNumerator31At40 : rangeSlice5911 (sixSlice4d7f 31 5) 40 32 = [] :=
  (joinSlices5911 (joinSlices5911 (joinSlices5911 step40 step48) step56) step64)

end ResidualEffectiveBound
