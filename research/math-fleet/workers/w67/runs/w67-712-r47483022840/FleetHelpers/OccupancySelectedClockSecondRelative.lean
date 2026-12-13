import Mathlib

namespace FleetHelpers.OccupancySelectedClockSecondRelative

def tri : ℕ → ℚ
  | 0 => 0
  | n+1 => tri n + (n : ℚ)

theorem tri_nonneg (n : ℕ) : 0 ≤ tri n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
      exact add_nonneg ih (Nat.cast_nonneg n)

theorem tri_formula (n : ℕ) :
    2 * tri n = (n : ℚ) * ((n : ℚ)-1) := by
  induction n with
  | zero => norm_num [tri]
  | succ n ih =>
      simp only [tri, Nat.cast_succ]
      nlinarith [ih]

theorem pow_second (d : ℚ) (hd : 0 ≤ d) (n : ℕ) :
    1 + (n : ℚ)*d + tri n*d^2 ≤ (1+d)^n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
      have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+d by linarith)
      have ht := mul_nonneg (tri_nonneg n) (pow_nonneg hd 3)
      calc
        1 + ((n+1 : ℕ) : ℚ)*d + tri (n+1)*d^2
            ≤ (1 + (n : ℚ)*d + tri n*d^2)*(1+d) := by
              simp only [tri, Nat.cast_succ]
              nlinarith [ht]
        _ ≤ (1+d)^n*(1+d) := hm
        _ = (1+d)^(n+1) := (pow_succ _ _).symm

theorem group_step (a b c d : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    1+(a+c)+(b+d+a*c) ≤ (1+a+b)*(1+c+d) := by
  nlinarith [mul_nonneg ha hd, mul_nonneg hb hc, mul_nonneg hb hd]

theorem exact_rank14_gap5_gain :
    (997680192473585146490794058897 : ℚ)/10^30 <
      997680192473585146490810069343/10^30 := by norm_num

theorem exact_rank14_gap6_gain :
    (999165554031112861604290063654 : ℚ)/10^30 <
      999165554031112861604291497983/10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockSecondRelative
