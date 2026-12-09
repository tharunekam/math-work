import ResidualSix7B0x4d7f
import ResidualSix7B8x4d7f
import ResidualSix7B40x4d7f

/-! Low binary exponents for the six-prime stripped residual balance with numerator 7. -/

namespace ResidualEffectiveBound

theorem six_first72_7 : (List.range 72).flatMap (sixSlice4d7f 7 3) = [(6, [3, 5, 13])] :=
  finishSlices5911 (joinSlices5911 (joinSlices5911 sixNumerator7At0 sixNumerator7At8) sixNumerator7At40)

end ResidualEffectiveBound
