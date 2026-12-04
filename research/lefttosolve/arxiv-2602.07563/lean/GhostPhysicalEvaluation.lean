import TriangleEvaluator
import GhostH1Result

noncomputable section
namespace WastlundGhostPhysicalEvaluation
open WastlundTriangleEvaluator WastlundGhostPhysicalTriangle

/-- The original physical integral equals an explicit deterministic table
entry; every division in the table on the relevant triangle is legal. -/
theorem endpoint {k m n : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    evaluate m n k z k k = registeredIntegralValue k m n z := by
  obtain ⟨L,h0,ho,hd,hv⟩ := WastlundGhostH1Result.result k m n hk hm hn z hz
  exact (agrees (by omega) hm hn z hz L h0 ho hd k le_rfl k le_rfl).trans hv

end WastlundGhostPhysicalEvaluation
