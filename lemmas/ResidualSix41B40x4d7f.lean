import ResidualSix41From40To44x4d7f
import ResidualSix41From44To48x4d7f
import ResidualSix41From48To52x4d7f
import ResidualSix41From52To56x4d7f
import ResidualSix41From56To60x4d7f
import ResidualSix41From60To64x4d7f
import ResidualSix41From64To68x4d7f
import ResidualSix41From68To72x4d7f

/-! Exact integer calculation over a contiguous six-slot exponent interval. -/

namespace ResidualEffectiveBound

set_option maxRecDepth 40000 in
theorem sixNumerator41At40 : rangeSlice5911 (sixSlice4d7f 41 6) 40 32 = [] := by
  have first8 : rangeSlice5911 (sixSlice4d7f 41 6) 40 8 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 40) (leftCount := 4)
      (rightCount := 4) (xs := []) (ys := []) six41From40To44 six41From44To48
  have first12 : rangeSlice5911 (sixSlice4d7f 41 6) 40 12 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 40) (leftCount := 8)
      (rightCount := 4) (xs := []) (ys := []) first8 six41From48To52
  have first16 : rangeSlice5911 (sixSlice4d7f 41 6) 40 16 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 40) (leftCount := 12)
      (rightCount := 4) (xs := []) (ys := []) first12 six41From52To56
  have first20 : rangeSlice5911 (sixSlice4d7f 41 6) 40 20 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 40) (leftCount := 16)
      (rightCount := 4) (xs := []) (ys := []) first16 six41From56To60
  have first24 : rangeSlice5911 (sixSlice4d7f 41 6) 40 24 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 40) (leftCount := 20)
      (rightCount := 4) (xs := []) (ys := []) first20 six41From60To64
  have first28 : rangeSlice5911 (sixSlice4d7f 41 6) 40 28 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 40) (leftCount := 24)
      (rightCount := 4) (xs := []) (ys := []) first24 six41From64To68
  have first32 : rangeSlice5911 (sixSlice4d7f 41 6) 40 32 = [] :=
    joinSlices5911 (f := sixSlice4d7f 41 6) (first := 40) (leftCount := 28)
      (rightCount := 4) (xs := []) (ys := []) first28 six41From68To72
  exact first32

end ResidualEffectiveBound
