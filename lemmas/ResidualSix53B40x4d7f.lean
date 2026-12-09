import ResidualSix53From40To42x4d7f
import ResidualSix53From42To44x4d7f
import ResidualSix53From44To46x4d7f
import ResidualSix53From46To48x4d7f
import ResidualSix53From48To50x4d7f
import ResidualSix53From50To52x4d7f
import ResidualSix53From52To54x4d7f
import ResidualSix53From54To56x4d7f
import ResidualSix53From56To58x4d7f
import ResidualSix53From58To60x4d7f
import ResidualSix53From60To62x4d7f
import ResidualSix53From62To64x4d7f
import ResidualSix53From64To66x4d7f
import ResidualSix53From66To68x4d7f
import ResidualSix53From68To70x4d7f
import ResidualSix53From70To72x4d7f

/-! Exact integer calculation over a contiguous six-slot exponent interval. -/

namespace ResidualEffectiveBound

set_option maxRecDepth 40000 in
theorem sixNumerator53At40 : rangeSlice5911 (sixSlice4d7f 53 6) 40 32 = [] := by
  have first4 : rangeSlice5911 (sixSlice4d7f 53 6) 40 4 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 2)
      (rightCount := 2) (xs := []) (ys := []) six53From40To42 six53From42To44
  have first6 : rangeSlice5911 (sixSlice4d7f 53 6) 40 6 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 4)
      (rightCount := 2) (xs := []) (ys := []) first4 six53From44To46
  have first8 : rangeSlice5911 (sixSlice4d7f 53 6) 40 8 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 6)
      (rightCount := 2) (xs := []) (ys := []) first6 six53From46To48
  have first10 : rangeSlice5911 (sixSlice4d7f 53 6) 40 10 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 8)
      (rightCount := 2) (xs := []) (ys := []) first8 six53From48To50
  have first12 : rangeSlice5911 (sixSlice4d7f 53 6) 40 12 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 10)
      (rightCount := 2) (xs := []) (ys := []) first10 six53From50To52
  have first14 : rangeSlice5911 (sixSlice4d7f 53 6) 40 14 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 12)
      (rightCount := 2) (xs := []) (ys := []) first12 six53From52To54
  have first16 : rangeSlice5911 (sixSlice4d7f 53 6) 40 16 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 14)
      (rightCount := 2) (xs := []) (ys := []) first14 six53From54To56
  have first18 : rangeSlice5911 (sixSlice4d7f 53 6) 40 18 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 16)
      (rightCount := 2) (xs := []) (ys := []) first16 six53From56To58
  have first20 : rangeSlice5911 (sixSlice4d7f 53 6) 40 20 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 18)
      (rightCount := 2) (xs := []) (ys := []) first18 six53From58To60
  have first22 : rangeSlice5911 (sixSlice4d7f 53 6) 40 22 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 20)
      (rightCount := 2) (xs := []) (ys := []) first20 six53From60To62
  have first24 : rangeSlice5911 (sixSlice4d7f 53 6) 40 24 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 22)
      (rightCount := 2) (xs := []) (ys := []) first22 six53From62To64
  have first26 : rangeSlice5911 (sixSlice4d7f 53 6) 40 26 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 24)
      (rightCount := 2) (xs := []) (ys := []) first24 six53From64To66
  have first28 : rangeSlice5911 (sixSlice4d7f 53 6) 40 28 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 26)
      (rightCount := 2) (xs := []) (ys := []) first26 six53From66To68
  have first30 : rangeSlice5911 (sixSlice4d7f 53 6) 40 30 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 28)
      (rightCount := 2) (xs := []) (ys := []) first28 six53From68To70
  have first32 : rangeSlice5911 (sixSlice4d7f 53 6) 40 32 = [] :=
    joinSlices5911 (f := sixSlice4d7f 53 6) (first := 40) (leftCount := 30)
      (rightCount := 2) (xs := []) (ys := []) first30 six53From70To72
  exact first32

end ResidualEffectiveBound
