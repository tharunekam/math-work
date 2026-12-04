import QueueProductDisk
import QueueTerminalMass

noncomputable section
namespace WastlundQueuePhysicalSubdisk
open WastlundQueueHoldingProducts WastlundQueuePhysicalProducts WastlundQueueProductDisk

/-- Every admissible matching board has a closed origin disk obtained directly
from the mass and lengths of its actual holding paths. -/
theorem product_nonzero {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (u : ℂ) (hu : 4*(k:ℝ)*‖u‖ ≤ 1) : eval u (terminal m n k) ≠ 0 := by
  let b := 2*(2*(k:ℝ)-1)*‖u‖
  have hlen : 1 ≤ 2*k := by omega
  have bound (p : Atom) (hp : p ∈ terminal m n k) :
      0 ≤ p.weight ∧ ‖product u p.scales - 1‖ ≤ b := by
    obtain ⟨⟨hw,hs⟩, hl⟩ := terminal_control hm hn p hp
    have hl' : (p.scales.length:ℝ) ≤ 2*(k:ℝ)-1 := by
      have hc : (p.scales.length:ℝ) ≤ ((2*k-1:ℕ):ℝ) := by exact_mod_cast hl
      simpa only [Nat.cast_sub hlen,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hc
    have he := mul_le_mul_of_nonneg_right hl' (norm_nonneg u)
    have hr : (p.scales.length:ℝ)*‖u‖ ≤ 1/2 := by nlinarith only [he,hu,norm_nonneg u]
    exact ⟨hw,(deviation p.scales u hs hr).trans (by dsimp [b]; linarith)⟩
  have h := mixDeviation u (terminal m n k) b bound
  rw [weights hk hm hn, Complex.ofReal_one, one_mul] at h
  have hb : b < 1 := by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hup
    · simp [b, ← hu0]
    · dsimp [b]
      nlinarith only [hu,hup]
  intro he
  simp only [he,zero_sub,norm_neg,norm_one] at h
  linarith

end WastlundQueuePhysicalSubdisk
