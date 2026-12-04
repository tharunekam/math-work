import QueueLongDimensionPolynomial
import QueuePhysicalDeathPolynomial
import QueueDimensionTranspose

noncomputable section
open scoped BigOperators
namespace WastlundQueueLongDimension
open WastlundQueueScaledDeathRow WastlundQueueActualCentered WastlundQueuePhysicalCenteredBounds
open WastlundQueueEnergyRadius WastlundQueueMomentUnits
open WastlundGhostPhysicalTriangle

/-- Whole-disk theorem on a sorted board with an explicit, all-rank height. -/
theorem sorted {m n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (hsort : n ≤ m)
    (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ m) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    registeredIntegralValue k m n z ≠ 0 := by
  have hk0 : 0 < k := by omega
  have h1 : (1:ℝ) ≤ Real.sqrt (k:ℝ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (Nat.cast_nonneg k)]
    exact_mod_cast (show 1^2 ≤ k by omega)
  have hm : k < m := by
    have hp : (0:ℝ) < k := by exact_mod_cast hk0
    have h := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 18000*(k:ℝ) by positivity)
    exact_mod_cast (show (k:ℝ) < m by linarith)
  exact (WastlundQueuePhysicalDeathPolynomial.nonzero_iff hk hm hn z hz).mpr
    (WastlundQueueLongDimensionPolynomial.sorted hk hn hsort hsize z hz)

/-- The matching integral throughout its conjectured disk, for either
dimension at least 18000 times k times the square root of k. -/
theorem integral {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ (max m n:ℕ))
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) : registeredIntegralValue k m n z ≠ 0 := by
  rcases le_total n m with h | h
  · rw [max_eq_left h] at hsize
    exact sorted hk hn h hsize z hz
  · rw [max_eq_right h] at hsize
    rw [WastlundQueueDimensionTranspose.integral_transpose k m n z]
    exact sorted hk hm h hsize z (by simpa only [mul_comm (n:ℝ)] using hz)

end WastlundQueueLongDimension
