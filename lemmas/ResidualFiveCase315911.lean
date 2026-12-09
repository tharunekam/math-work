import ResidualFiveRange5911

/-! Exhaustive calculation of the five-factor Euler balance for numerator 31. -/

namespace ResidualEffectiveBound

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem five_range_31 : fiveRange5911 31 5 = [] := by decide +kernel

end ResidualEffectiveBound
