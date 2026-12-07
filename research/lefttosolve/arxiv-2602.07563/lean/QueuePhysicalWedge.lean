import QueueHoldingAngle
import QueuePhysicalProducts

noncomputable section
namespace WastlundQueuePhysicalWedge

open WastlundQueueHoldingProducts WastlundQueueHoldingWedge

/-- Full wedge for the rational continuation of the exact physical queue. -/
theorem continuation {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    {u : ℂ} (hu : 1-u ≠ 0) (hangle : ((2*k-1 : ℕ) : ℝ)*|(1-u).arg| < Real.pi) :
    eval u (terminal m n k) ≠ 0 := by
  apply angle_nonzero hu hangle _ (terminal_control hm hn)
  rw [WastlundQueuePhysicalProducts.weights hk hm hn]
  norm_num

/-- The same wedge on the catalog disk of the registered physical integral. -/
theorem integral {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {u : ℂ} (hu : 1-u ≠ 0) (hangle : ((2*k-1 : ℕ) : ℝ)*|(1-u).arg| < Real.pi)
    (hz : ‖argument m n k u‖ < ((m : ℝ)*n)/k) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n (argument m n k u) ≠ 0 := by
  rw [WastlundQueuePhysicalProducts.integral_eq_products hk hm hn _ hz]
  exact continuation (by omega) hm hn hu hangle

/-- Centered disk of radius sin (π/(2k-1)), using the original scaling mn/k. -/
theorem centered {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {u : ℂ} (hu : ‖u‖ < Real.sin (Real.pi/((2*k-1 : ℕ) : ℝ))) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n (argument m n k u) ≠ 0 := by
  obtain ⟨ht,hangle⟩ := centered_angle (show 2 ≤ 2*k-1 by omega) hu
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrad : (0 : ℝ) < (m : ℝ)*n/k := div_pos (mul_pos hm' hn') hk'
  apply integral hk hm hn ht hangle
  have hnorm : ‖u‖ < 1 := hu.trans_le (Real.sin_le_one _)
  rw [argument, norm_mul, norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast, Complex.norm_natCast]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hnorm hrad

end WastlundQueuePhysicalWedge
