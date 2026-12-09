import ResidualSixRange4d7f
import ResidualFiveSlices5911

/-! Exact integer calculation over a contiguous six-slot exponent interval. -/

namespace ResidualEffectiveBound

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem six53From20To22 : rangeSlice5911 (sixSlice4d7f 53 6) 20 2 = [] := by
  decide +kernel

end ResidualEffectiveBound
