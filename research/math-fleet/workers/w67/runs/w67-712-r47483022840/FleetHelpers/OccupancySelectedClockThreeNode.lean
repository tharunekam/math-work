import Mathlib

namespace FleetHelpers.OccupancySelectedClockThreeNode

-- Normalized uniform-moment upper comparison, for positive even index j+1.
theorem upper_moment (j : ℕ) : 576^j*(2*j+3) ≤ 3*961^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    calc
      576^(j+1)*(2*(j+1)+3) = 576^j*(576*(2*j+5)) := by rw [pow_succ]; ring
      _ ≤ 576^j*(961*(2*j+3)) := Nat.mul_le_mul_left _ (by omega)
      _ = 961*(576^j*(2*j+3)) := by ring
      _ ≤ 961*(3*961^j) := Nat.mul_le_mul_left _ ih
      _ = 3*961^(j+1) := by rw [pow_succ]; ring

-- Normalized lower comparison against the preceding symmetric two-node rule.
theorem old_moment_dominance (j : ℕ) : 48*961^j ≤ 49*1764^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    calc
      48*961^(j+1) = 961*(48*961^j) := by rw [pow_succ]; ring
      _ ≤ 1764*(48*961^j) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 1764*(49*1764^j) := Nat.mul_le_mul_left _ ih
      _ = 49*1764^(j+1) := by rw [pow_succ]; ring

theorem exact_rank14_gain :
    (999165554030894826891188165100 : ℚ) / 10^30 <
      999165554030904625682833527189 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockThreeNode
