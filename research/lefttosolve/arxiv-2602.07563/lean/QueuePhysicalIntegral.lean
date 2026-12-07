import QueueOccupationTriangle
import GhostPhysicalEvaluation

noncomputable section
namespace WastlundQueuePhysicalIntegral

/-- The registered integral equals the total positive-population queue endpoint.
The recursively constructed denominator never divides by the terminal horizon. -/
theorem integral_eq_queue {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n z =
      WastlundQueueOccupationMoments.incoming (k+1) 0
        (WastlundQueueOccupationRow.stages m n k z k) :=
  (WastlundGhostPhysicalEvaluation.endpoint hk hm hn z hz).symm.trans
    (WastlundQueueOccupationTriangle.evaluate_eq_total (by omega) hm hn hz)

end WastlundQueuePhysicalIntegral
