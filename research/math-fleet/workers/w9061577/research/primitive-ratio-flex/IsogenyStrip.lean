import Mathlib

namespace W9061577.IsogenyStrip

theorem real_degrees {a b : ℕ} (ha : a≤163) (hb : b≤163)
    (h₁ : 163*a<164*b) (h₂ : 163*b<164*a) : a=b := by omega

theorem imaginary_degrees {a b : ℕ} (ha : a≤163) (hl : 3*a<b)
    (hu : 225*b<676*a) : False := by omega

theorem real_strip_width : (26*163 : ℕ)^2 < 3*(15*164)^2 := by decide

theorem series_tail_margin : (1 : ℚ)/1000 <
    1-240*(27/6250)+2160*(27/6250)^2 -
    12960*(27/6250)^3/(1-3*(27/6250)) := by norm_num

theorem family_strip : (442368 : ℚ)/(700*1200^4)<1/10^9 := by norm_num

theorem parameter_comparison (z w : ℚ) :
    (1+z)^2*(1-w+w^2)-(1+w)^2*(1-z+z^2)=3*(z-w)*(1-z*w) := by ring

def denominator (n t : ℚ) : ℚ := (4-4*t-27*n^2)^2-432*t*n^2

theorem invariant_comparison (n t s : ℚ) :
    t*denominator n s-s*denominator n t=(t-s)*((4-27*n^2)^2-16*s*t) := by
  unfold denominator
  ring

end W9061577.IsogenyStrip
