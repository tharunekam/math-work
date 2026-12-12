import Mathlib

namespace FleetHelpers.OccupancySelectedClockJointQuadrature

theorem centered_even_moment (j : ℕ) : 16^j*(2*j+1) ≤ 49^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    calc
      16^(j+1)*(2*(j+1)+1) = 16^j*(16*(2*j+3)) := by rw [pow_succ] <;> ring
      _ ≤ 16^j*(49*(2*j+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 49*(16^j*(2*j+1)) := by ring
      _ ≤ 49*49^j := Nat.mul_le_mul_left _ ih
      _ = 49^(j+1) := by rw [pow_succ] <;> ring

theorem rational_even_moment (j : ℕ) :
    (4/49 : ℚ)^j ≤ 1 / ((4:ℚ)^j*(2*(j:ℚ)+1)) := by
  have h : (16:ℚ)^j*(2*(j:ℚ)+1) ≤ (49:ℚ)^j := by
    exact_mod_cast centered_even_moment j
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    (4:ℚ)^j * ((4:ℚ)^j*(2*(j:ℚ)+1)) =
        (16:ℚ)^j*(2*(j:ℚ)+1) := by rw [← mul_assoc, ← mul_pow] <;> norm_num
    _ ≤ (49:ℚ)^j := h
    _ = 1*(49:ℚ)^j := by ring

theorem weighted_moments (n : ℕ) (c : ℕ → ℚ)
    (hc : ∀ j ∈ Finset.range n, 0 ≤ c j) :
    (∑ j ∈ Finset.range n, c j * (4/49 : ℚ)^j) ≤
      ∑ j ∈ Finset.range n, c j * (1 / ((4:ℚ)^j*(2*(j:ℚ)+1))) := by
  exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (rational_even_moment j) (hc j hj))

theorem exact_rank14_gain :
    (999165554030688904244252484794 : ℚ) / 10^30 <
      999165554030894826891188165100 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockJointQuadrature
