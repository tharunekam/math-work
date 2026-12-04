import QueueDeathPolynomial
import QueuePhysicalIntegral

noncomputable section
namespace WastlundQueuePhysicalDeathPolynomial

/-- The full physical MGF equals the price-zero-in-the-mark death sum times
its nonzero actual no-death reference. -/
theorem integral_eq {m n k : ℕ} (hk : 2 ≤ k) (hm : k < m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n z =
      WastlundQueueDeathPolynomial.polynomial m n k z 1 k *
        WastlundQueueDeathFlux.mass m n k z k 0 := by
  rw [WastlundQueuePhysicalIntegral.integral_eq_queue hk hm.le hn z hz]
  exact (WastlundQueueDeathPolynomial.recover_at_one (by omega) hm hn hz k le_rfl).symm

theorem nonzero_iff {m n k : ℕ} (hk : 2 ≤ k) (hm : k < m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n z ≠ 0 ↔
      WastlundQueueDeathPolynomial.polynomial m n k z 1 k ≠ 0 := by
  rw [integral_eq hk hm hn z hz]
  simp [WastlundQueueDeathReference.reference_ne (by omega : 0 < k) hm hn hz k le_rfl]

end WastlundQueuePhysicalDeathPolynomial
