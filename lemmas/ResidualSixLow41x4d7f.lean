import ResidualSix41B0x4d7f
import ResidualSix41B8x4d7f
import ResidualSix41B40x4d7f

/-! Low binary exponents for the six-prime stripped residual balance with numerator 41. -/

namespace ResidualEffectiveBound

set_option maxRecDepth 40000 in
theorem six_first72_41 : (List.range 72).flatMap (sixSlice4d7f 41 6) = [] := by
  have first40 : rangeSlice5911 (sixSlice4d7f 41 6) 0 40 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 0) (leftCount := 8)
      (rightCount := 32) (xs := []) (ys := []) sixNumerator41At0 sixNumerator41At8
  have first72 : rangeSlice5911 (sixSlice4d7f 41 6) 0 72 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 0) (leftCount := 40)
      (rightCount := 32) (xs := []) (ys := []) first40 sixNumerator41At40
  exact finishSlices5911 (f := sixSlice4d7f 41 6) (count := 72) (xs := []) first72

end ResidualEffectiveBound
