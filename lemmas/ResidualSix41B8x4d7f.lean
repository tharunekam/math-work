import ResidualSix41From8To12x4d7f
import ResidualSix41From12To16x4d7f
import ResidualSix41From16To20x4d7f
import ResidualSix41From20To24x4d7f
import ResidualSix41From24To28x4d7f
import ResidualSix41From28To32x4d7f
import ResidualSix41From32To36x4d7f
import ResidualSix41From36To40x4d7f

/-! Exact integer calculation over a contiguous six-slot exponent interval. -/

namespace ResidualEffectiveBound

set_option maxRecDepth 40000 in
theorem sixNumerator41At8 : rangeSlice5911 (sixSlice4d7f 41 6) 8 32 = [] := by
  have first8 : rangeSlice5911 (sixSlice4d7f 41 6) 8 8 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 8) (leftCount := 4)
      (rightCount := 4) (xs := []) (ys := []) six41From8To12 six41From12To16
  have first12 : rangeSlice5911 (sixSlice4d7f 41 6) 8 12 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 8) (leftCount := 8)
      (rightCount := 4) (xs := []) (ys := []) first8 six41From16To20
  have first16 : rangeSlice5911 (sixSlice4d7f 41 6) 8 16 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 8) (leftCount := 12)
      (rightCount := 4) (xs := []) (ys := []) first12 six41From20To24
  have first20 : rangeSlice5911 (sixSlice4d7f 41 6) 8 20 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 8) (leftCount := 16)
      (rightCount := 4) (xs := []) (ys := []) first16 six41From24To28
  have first24 : rangeSlice5911 (sixSlice4d7f 41 6) 8 24 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 8) (leftCount := 20)
      (rightCount := 4) (xs := []) (ys := []) first20 six41From28To32
  have first28 : rangeSlice5911 (sixSlice4d7f 41 6) 8 28 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 8) (leftCount := 24)
      (rightCount := 4) (xs := []) (ys := []) first24 six41From32To36
  have first32 : rangeSlice5911 (sixSlice4d7f 41 6) 8 32 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 8) (leftCount := 28)
      (rightCount := 4) (xs := []) (ys := []) first28 six41From36To40
  exact first32

end ResidualEffectiveBound
