import Mathlib

namespace FleetHelpers.OccupancySelectedClockFourNode

def m (j : ℕ) : ℕ := 184*121^j+167*4^j

theorem step_bound (j : ℕ) : m (j+1) ≤ 121*m j := by
  simp only [m, pow_succ]
  omega

theorem second_moment : m 1 * 3 = 351*196 := by norm_num [m]

theorem fourth_moment_dominance : 351*961*196^2*576^2 ≤ m 2*1728*961^2 := by
  norm_num [m]

theorem upper_tail (j : ℕ) : m (j+2)*(2*j+5) ≤ 351*196^(j+2) := by
  induction j with
  | zero => norm_num [m]
  | succ j ih =>
    change m (j+2+1)*(2*(j+1)+5) ≤ 351*196^(j+2+1)
    calc
      m (j+2+1)*(2*(j+1)+5) ≤ (121*m (j+2))*(2*(j+1)+5) :=
        Nat.mul_le_mul_right _ (step_bound (j+2))
      _ = m (j+2)*(121*(2*(j+1)+5)) := by ring
      _ ≤ m (j+2)*(196*(2*j+5)) := Nat.mul_le_mul_left _ (by omega)
      _ = 196*(m (j+2)*(2*j+5)) := by ring
      _ ≤ 196*(351*196^(j+2)) := Nat.mul_le_mul_left _ ih
      _ = 351*196^(j+2+1) := by rw [pow_succ]; ring

theorem outer_dominance (j : ℕ) :
    (351*961)*112896^(j+3) ≤ (184*1728)*116281^(j+3) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    change (351*961)*112896^(j+3+1) ≤ (184*1728)*116281^(j+3+1)
    calc
      (351*961)*112896^(j+3+1) = 112896*((351*961)*112896^(j+3)) := by rw [pow_succ]; ring
      _ ≤ 116281*((351*961)*112896^(j+3)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 116281*((184*1728)*116281^(j+3)) := Nat.mul_le_mul_left _ ih
      _ = (184*1728)*116281^(j+3+1) := by rw [pow_succ]; ring

theorem exact_rank14_gain :
    (999165554030904625682833527189 : ℚ) / 10^30 <
      999165554030904644033680046894 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockFourNode
