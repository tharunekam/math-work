import ResidualSix53From8To10x4d7f
import ResidualSix53From10To12x4d7f
import ResidualSix53From12To14x4d7f
import ResidualSix53From14To16x4d7f
import ResidualSix53From16To18x4d7f
import ResidualSix53From18To20x4d7f
import ResidualSix53From20To22x4d7f
import ResidualSix53From22To24x4d7f
import ResidualSix53From24To26x4d7f
import ResidualSix53From26To28x4d7f
import ResidualSix53From28To30x4d7f
import ResidualSix53From30To32x4d7f
import ResidualSix53From32To34x4d7f
import ResidualSix53From34To36x4d7f
import ResidualSix53From36To38x4d7f
import ResidualSix53From38To40x4d7f

/-! Exact integer calculation over a contiguous six-slot exponent interval. -/

namespace ResidualEffectiveBound

set_option maxRecDepth 40000 in
theorem sixNumerator53At8 : rangeSlice5911 (sixSlice4d7f 53 6) 8 32 = [] := by
  have first4 : rangeSlice5911 (sixSlice4d7f 53 6) 8 4 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 2)
      (rightCount := 2) (xs := []) (ys := []) six53From8To10 six53From10To12
  have first6 : rangeSlice5911 (sixSlice4d7f 53 6) 8 6 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 4)
      (rightCount := 2) (xs := []) (ys := []) first4 six53From12To14
  have first8 : rangeSlice5911 (sixSlice4d7f 53 6) 8 8 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 6)
      (rightCount := 2) (xs := []) (ys := []) first6 six53From14To16
  have first10 : rangeSlice5911 (sixSlice4d7f 53 6) 8 10 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 8)
      (rightCount := 2) (xs := []) (ys := []) first8 six53From16To18
  have first12 : rangeSlice5911 (sixSlice4d7f 53 6) 8 12 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 10)
      (rightCount := 2) (xs := []) (ys := []) first10 six53From18To20
  have first14 : rangeSlice5911 (sixSlice4d7f 53 6) 8 14 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 12)
      (rightCount := 2) (xs := []) (ys := []) first12 six53From20To22
  have first16 : rangeSlice5911 (sixSlice4d7f 53 6) 8 16 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 14)
      (rightCount := 2) (xs := []) (ys := []) first14 six53From22To24
  have first18 : rangeSlice5911 (sixSlice4d7f 53 6) 8 18 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 16)
      (rightCount := 2) (xs := []) (ys := []) first16 six53From24To26
  have first20 : rangeSlice5911 (sixSlice4d7f 53 6) 8 20 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 18)
      (rightCount := 2) (xs := []) (ys := []) first18 six53From26To28
  have first22 : rangeSlice5911 (sixSlice4d7f 53 6) 8 22 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 20)
      (rightCount := 2) (xs := []) (ys := []) first20 six53From28To30
  have first24 : rangeSlice5911 (sixSlice4d7f 53 6) 8 24 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 22)
      (rightCount := 2) (xs := []) (ys := []) first22 six53From30To32
  have first26 : rangeSlice5911 (sixSlice4d7f 53 6) 8 26 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 24)
      (rightCount := 2) (xs := []) (ys := []) first24 six53From32To34
  have first28 : rangeSlice5911 (sixSlice4d7f 53 6) 8 28 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 26)
      (rightCount := 2) (xs := []) (ys := []) first26 six53From34To36
  have first30 : rangeSlice5911 (sixSlice4d7f 53 6) 8 30 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 28)
      (rightCount := 2) (xs := []) (ys := []) first28 six53From36To38
  have first32 : rangeSlice5911 (sixSlice4d7f 53 6) 8 32 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 8) (leftCount := 30)
      (rightCount := 2) (xs := []) (ys := []) first30 six53From38To40
  exact first32

end ResidualEffectiveBound
