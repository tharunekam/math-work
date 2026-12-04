import GhostColumnEdge
import GhostDeletedProjection
import GhostColumnAssembly

noncomputable section
namespace WastlundGhostColumnStage
open WastlundGhostPhysicalTriangle WastlundGhostColumnAssembly

/-- The physical column equation at all successor stages, with the erased
ordinary column projected out before taking the rate-zero limit. -/
theorem edge {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) (hz : ‖z‖ < (m:ℝ)*n/k)
    (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) (d : ℕ) :
    ((n-k+i:ℕ):ℂ)*A k m n z i d =
      ((n-k+i:ℕ):ℂ)*F k m n z (i-1) d +
      ((d+1:ℕ):ℂ)*z*F k m n z i (d+1) := by
  cases i with
  | zero => omega
  | succ j =>
    let b : Fin (n-k+j+1) := ⟨0,Nat.zero_lt_succ _⟩
    have he := WastlundGhostColumnEdge.actual (hik.trans hm) (by omega : j ≤ n-k+j)
      b z d (WastlundGhostBoardStages.stageTilt hik hm hn z hz)
    rw [WastlundGhostDeletedProjection.stage hik hm hn b z hz d] at he
    exact he

end WastlundGhostColumnStage

#print axioms WastlundGhostColumnStage.edge
