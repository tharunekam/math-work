import Mathlib

namespace FleetHelpers.OccupancyRecursiveTierCompactification

/-- Cross-multiplied reciprocal perturbation bound for multiplicative rounding. -/
theorem reciprocal_rounding (s t δ : ℚ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hd : 0 ≤ δ) (ht : t ≤ (1+δ)*s) :
    4*(t-s) ≤ δ*(1+s)*(1+t) := by
  have h₁ : 4*(t-s) ≤ 4*δ*s := by linarith only [ht]
  have h₂ : 4*s ≤ (1+s)*(1+s) := by nlinarith only [sq_nonneg (s-1)]
  have h₃ : δ*(4*s) ≤ δ*((1+s)*(1+s)) :=
    mul_le_mul_of_nonneg_left h₂ hd
  have h₄ : (1+s)*(1+s) ≤ (1+s)*(1+t) :=
    mul_le_mul_of_nonneg_left (by linarith only [hst]) (by linarith only [hs])
  have h₅ := mul_le_mul_of_nonneg_left h₄ hd
  nlinarith only [h₁,h₃,h₅]

/-- Two-factor telescoping estimate for factors in the unit interval. -/
theorem two_factor_gap (a b c d : ℚ) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  calc
    |a*b-c*d| = |(a-c)*b+c*(b-d)| := by rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
    _ ≤ |(a-c)*b|+|c*(b-d)| := abs_add_le _ _
    _ = |a-c| * b + c * |b-d| := by rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hc]
    _ ≤ |a-c|+|b-d| :=
      add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb1)
        (mul_le_of_le_one_left (abs_nonneg _) hc1)

end FleetHelpers.OccupancyRecursiveTierCompactification
