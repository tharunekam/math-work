import QueueAntidiagonalWedge
import QueuePhysicalProducts

noncomputable section
namespace WastlundQueuePhysicalAntidiagonal

open WastlundQueueHoldingProducts WastlundQueueAntidiagonalStages WastlundQueueHoldingWedge

theorem integral {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n) {u : ℂ}
    (ht : 1-u ≠ 0) (hw : ((2*k-3 : ℕ) : ℝ)*|(1-u).arg| < Real.pi)
    (hz : ‖argument m n k u‖ < ((m : ℝ)*n)/k) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n (argument m n k u) ≠ 0 := by
  rw [WastlundQueuePhysicalProducts.integral_eq_products hk hm hn _ hz]
  exact continuation hk hm hn ht hw

theorem centered {m n k : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) (hn : k ≤ n) {u : ℂ}
    (hu : ‖u‖ < Real.sin (Real.pi/((2*k-3 : ℕ) : ℝ))) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n (argument m n k u) ≠ 0 := by
  obtain ⟨ht,hangle⟩ := centered_angle (show 2 ≤ 2*k-3 by omega) hu
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply integral (by omega) hm hn ht hangle
  have hnorm : ‖u‖ < 1 := hu.trans_le (Real.sin_le_one _)
  simp only [argument,norm_mul,norm_div,Complex.norm_natCast]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hnorm (div_pos (mul_pos hm' hn') hk')

end WastlundQueuePhysicalAntidiagonal
