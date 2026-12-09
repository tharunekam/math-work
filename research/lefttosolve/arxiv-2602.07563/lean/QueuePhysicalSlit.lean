import QueueHoldingSlit
import QueuePhysicalProducts

noncomputable section
open scoped BigOperators
namespace WastlundQueuePhysicalSlit

open WastlundQueueHoldingProducts

/-- On the full slit plane the rational queue continuation has this bound. -/
theorem continuation {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) (hR : R < 1) :
    ‖eval (slitArgument w) (terminal m n k)‖ ≤ (WastlundSlitHolding.bound R)^(2*k-1) := by
  rw [eval_terminal]
  exact terminal_slit_bound hm hn hw hR (WastlundQueuePhysicalProducts.zeroMass hk hm hn)

/-- On the catalog disk the bound applies to the physical integral itself. -/
theorem integral {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) (hR : R < 1)
    (hz : ‖argument m n k (slitArgument w)‖ < ((m : ℝ)*n)/k) :
    ‖WastlundGhostPhysicalTriangle.registeredIntegralValue k m n
      (argument m n k (slitArgument w))‖ ≤ (WastlundSlitHolding.bound R)^(2*k-1) := by
  rw [WastlundQueuePhysicalProducts.integral_eq_products hk hm hn _ hz]
  exact continuation (by omega) hm hn hw hR

end WastlundQueuePhysicalSlit
