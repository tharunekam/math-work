import Mathlib

namespace FleetHelpers.OccupancyPrioritySwap

/-- Conditional selection probability numerator without division. -/
theorem geometric_telescope (z : ℝ) (n : ℕ) :
    (1 - z) * (Finset.range n).sum (fun i => z ^ i) = 1 - z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem geometric_nonneg (z : ℝ) (hz : 0 ≤ z) (n : ℕ) :
    0 ≤ (Finset.range n).sum (fun i => z ^ i) := by
  apply Finset.sum_nonneg
  intro i hi
  exact pow_nonneg hz i

theorem geometric_le_count (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (n : ℕ) :
    (Finset.range n).sum (fun i => z ^ i) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hp : z ^ n ≤ 1 := by
      simpa using (pow_le_pow_left₀ hz hz1 n)
    exact add_le_add ih hp

/-- The prefix for subsequent child types is invariant under an adjacent swap. -/
theorem prefix_swap (a u v : ℝ) : a * u * v = a * v * u := by
  ring

/-- The exact two-type change in the residual selected-child survival objective. -/
theorem adjacent_swap_delta (bi bj u v x y : ℝ) (m n : ℕ) :
    (bi * (1 - v * x) ^ m + bj * (1 - y) ^ n) -
      (bi * (1 - x) ^ m + bj * (1 - u * y) ^ n) =
      bi * ((1 - v * x) ^ m - (1 - x) ^ m) -
        bj * ((1 - u * y) ^ n - (1 - y) ^ n) := by
  ring

/-- Deferring a type behind another type cannot lower its own survival factor. -/
theorem defer_factor_mono (x v : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hv1 : v ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ (1 - v * x) ^ m := by
  apply pow_le_pow_left₀ (sub_nonneg.mpr hx1)
  have h : v * x ≤ 1 * x := mul_le_mul_of_nonneg_right hv1 hx
  linarith

end FleetHelpers.OccupancyPrioritySwap
