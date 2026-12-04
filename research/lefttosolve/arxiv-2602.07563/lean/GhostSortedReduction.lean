import GhostBoardTranspose
import TriangleEvaluator

noncomputable section
namespace WastlundGhostSortedReduction
open WastlundTriangleEvaluator WastlundGhostPhysicalTriangle

theorem endpoint {k m n : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    evaluate m n k z k k = registeredIntegralValue k m n z := by
  obtain ⟨L,h0,ho,hd,hv⟩ := WastlundGhostH1Result.result k m n hk hm hn z hz
  exact (agrees (by omega) hm hn z hz L h0 ho hd k le_rfl k le_rfl).trans hv

/-- The terminal evaluation is symmetric in the two dimensions although
the triangular algorithm itself uses different row and column parameters. -/
theorem evaluate_transpose {k m n : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    evaluate m n k z k k = evaluate n m k z k k := by
  have ht : ‖z‖ < ((n:ℝ)*m)/k := by simpa only [mul_comm (m:ℝ) (n:ℝ)] using hz
  exact (endpoint hk hm hn z hz).trans
    ((WastlundGhostBoardTranspose.integral_transpose k m n z).trans (endpoint hk hn hm z ht).symm)

/-- Literal H3 proposition in proposed reduction #172896, immutable source
blob 2179c94aa0dc5e15c9e902b785911eceafad4a45. -/
def H3 : Prop :=
  ∀ k m n : ℕ, 5 ≤ k → k ≤ m → k ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L k k ≠ 0

/-- One deterministic recurrence calculation for each sorted pair of dimensions. -/
def sortedDisk : Prop :=
  ∀ k m n : ℕ, 5 ≤ k → k ≤ m → m ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m:ℝ)*n)/k → evaluate m n k z k k ≠ 0

/-- Exact equivalence, using the proved physical existence of an array and
the kernel-proven board transpose. This does not assume that H3 is true. -/
theorem iff_sorted : H3 ↔ sortedDisk := by
  constructor
  · intro h k m n hk hm hmn z hz
    have hn := hm.trans hmn
    obtain ⟨L,h0,ho,hd,_⟩ := WastlundGhostH1Result.result k m n (by omega) hm hn z hz
    have hv := h k m n hk hm hn z hz L h0 ho hd
    rw [agrees (by omega) hm hn z hz L h0 ho hd k le_rfl k le_rfl]
    exact hv
  · intro h k m n hk hm hn z hz L h0 ho hd
    rw [← agrees (by omega) hm hn z hz L h0 ho hd k le_rfl k le_rfl]
    rcases le_total m n with hmn | hnm
    · exact h k m n hk hm hmn z hz
    · rw [evaluate_transpose (by omega) hm hn z hz]
      apply h k n m hk hn hnm z
      simpa only [mul_comm (m:ℝ) (n:ℝ)] using hz

end WastlundGhostSortedReduction
