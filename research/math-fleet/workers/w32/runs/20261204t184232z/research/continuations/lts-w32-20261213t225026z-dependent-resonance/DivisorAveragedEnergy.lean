import Mathlib

namespace W32DivisorAveragedEnergy

theorem local_nonzero_energy_identity (q : ℝ) :
    ((2*q^3+q)/3)^2-q^4-q^6/4 =
      q^2*((q^2-4)*(7*q^2+8)+36)/36 := by ring

theorem local_nonzero_energy_lower (q : ℝ) (hq : 2 ≤ q) :
    q^6/4 ≤ ((2*q^3+q)/3)^2-q^4 := by
  have hq2 : 0 ≤ q^2-4 := by
    nlinarith [mul_nonneg (show 0 ≤ q-2 by linarith) (show 0 ≤ q+2 by linarith)]
  have hpos : 0 ≤ (q^2-4)*(7*q^2+8)+36 := by
    have hm := mul_nonneg hq2 (show 0 ≤ 7*q^2+8 by positivity)
    linarith
  have h := local_nonzero_energy_identity q
  have hn : 0 ≤ q^2*((q^2-4)*(7*q^2+8)+36)/36 := by
    exact div_nonneg (mul_nonneg (sq_nonneg q) hpos) (by norm_num)
  linarith

theorem gaussian_divisor_constant : (4 : ℕ)*72^2*3 < 2^16 := by norm_num

theorem local_growth_three : (2 : ℚ)*(2+1/9)^2/9 = 722/729 := by norm_num

theorem local_growth_four : (2 : ℚ)*(2+1/16)^2/9 = 121/128 := by norm_num

theorem split_allocation_factor (a b : ℕ) : a+b+1 ≤ (a+1)*(b+1) := by
  nlinarith [Nat.zero_le (a*b)]

theorem fan_norm_difference (t : ℤ) :
    ((25*t^2+14*t-1)^2+(5*t^2-15*t-4)^2) -
    ((25*t^2+14*t-1)^2+(3*t^2-15*t-4)^2) =
      4*t^2*(t-4)*(4*t+1) := by ring

theorem fan_actual_common_pin_collision :
    ((-7 : ℤ)+462)^2+(60-44)^2 = 207281 ∧
    ((-7 : ℤ)+462)^2+(60-76)^2 = 207281 := by norm_num

theorem fan_distinct_polynomial_labels :
    (25+14-1 : ℤ)^2+(5-15-4)^2 = 1640 ∧
    (25+14-1 : ℤ)^2+(3-15-4)^2 = 1700 := by norm_num

end W32DivisorAveragedEnergy
