import Mathlib

namespace W32AdjacentPairCode

theorem support_cutoff_gap : (8 : ℚ)/9-96/109 = 8/981 := by norm_num

theorem binary_entropy_certificate :
    (109 : ℕ)^218 > 2^109*12^24*97^194 := by norm_num

theorem difference_linear_constant (a b x : ℂ) :
    (x-a)*(x+1-b)-(x+1-a)*(x-b) = b-a := by ring

theorem paired_normalized_weight (a b c d t : ℤ) :
    ((a*t)*(c*t)-(b*t)*(d*t))^2+
      ((a*t)*(d*t)+(b*t)*(c*t))^2 =
        t^4*((a^2+b^2)*(c^2+d^2)) := by ring

end W32AdjacentPairCode
