import Mathlib

namespace FleetHelpers.OccupancySelectedClockAsymmetricCurvature

theorem geometric_gap (v : ℝ) (n : ℕ) :
    v - v ^ (n + 1) = (1 - v) * ((Finset.range n).sum fun j => v ^ (j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_eq_add_one, Finset.sum_range_succ, mul_add, ← ih, pow_succ v (n + 1)]
    ring

theorem gap_step (v : ℝ) (n : ℕ) :
    v - v ^ (n + 1 + 1) = (v - v ^ (n + 1)) + (1 - v) * v ^ (n + 1) := by
  rw [pow_succ v (n + 1)]
  ring

theorem gap_step_nonneg (v : ℝ) (n : ℕ) (hv : 0 ≤ v) (h1 : v ≤ 1) :
    v - v ^ (n + 1) ≤ v - v ^ (n + 1 + 1) := by
  rw [gap_step]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h1) (pow_nonneg hv _))

theorem exact_rank14_gap6_gain :
    (999165554031111817760259621782 : ℚ) / 10^30 <
      999165554031112838484265664219 / 10^30 := by norm_num

theorem exact_rank14_gap5_gain :
    (997680192473583788311883265601 : ℚ) / 10^30 <
      997680192473585105235325564795 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockAsymmetricCurvature
