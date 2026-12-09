import ResidualSix31B0x4d7f
import ResidualSix31B8x4d7f
import ResidualSix31B40x4d7f

/-! Low binary exponents for the six-prime stripped residual balance with numerator 31. -/

namespace ResidualEffectiveBound

theorem six_first72_31 : (List.range 72).flatMap (sixSlice4d7f 31 5) = [] :=
  finishSlices5911 (joinSlices5911 (joinSlices5911 sixNumerator31At0 sixNumerator31At8) sixNumerator31At40)

end ResidualEffectiveBound
