import Mathlib

namespace FleetHelpers.OccupancySelectedClockBinomialCurvature

theorem power_tail (v : ℝ) (n : ℕ) (hv : 0 ≤ v) (h1 : v ≤ 1) :
    v ^ (n + 2) ≤ v ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      v ^ (n + 1 + 2) = v ^ (n + 2) * v := by
        rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
      _ ≤ v ^ 2 * v := mul_le_mul_of_nonneg_right ih hv
      _ ≤ v ^ 2 := mul_le_of_le_one_right (sq_nonneg v) h1

theorem monomial_gap (v : ℝ) (n : ℕ) (hv : 0 ≤ v) (h1 : v ≤ 1) :
    v * (1 - v) ≤ v - v ^ (n + 2) := by
  nlinarith [power_tail v n hv h1]

theorem weighted_gap (v a : ℝ) (n : ℕ) (hv : 0 ≤ v) (h1 : v ≤ 1)
    (ha : 0 ≤ a) :
    a * (v * (1 - v)) ≤ a * (v - v ^ (n + 2)) :=
  mul_le_mul_of_nonneg_left (monomial_gap v n hv h1) ha

theorem exact_rank14_gap6_gain :
    (999165554031109681203324465971 : ℚ) / 10^30 <
      999165554031111817760259621782 / 10^30 := by norm_num

theorem exact_rank14_gap5_gain :
    (997680192473581040874335128283 : ℚ) / 10^30 <
      997680192473583788311883265601 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockBinomialCurvature
