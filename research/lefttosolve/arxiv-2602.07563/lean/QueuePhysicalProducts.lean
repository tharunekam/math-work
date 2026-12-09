import QueuePhysicalIntegral
import QueueTerminalMass

noncomputable section
open scoped BigOperators
namespace WastlundQueuePhysicalProducts
open WastlundQueueOccupationMoments WastlundQueueOccupationRow
open WastlundQueueOccupationNormalization WastlundQueueOccupationTriangle
open WastlundQueueHoldingProducts

/-- The finite atoms in this expression depend only on the board. Their weights
sum to one, and every scale is in [0,1] by terminal_control. -/
theorem integral_eq_products {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (u : ℂ) (hz : ‖argument m n k u‖ < ((m:ℝ)*n)/k) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n (argument m n k u) = eval u (terminal m n k) := by
  rw [eval_terminal, WastlundQueuePhysicalIntegral.integral_eq_queue hk hm hn _ hz]
  simp [incoming,c]

end WastlundQueuePhysicalProducts
