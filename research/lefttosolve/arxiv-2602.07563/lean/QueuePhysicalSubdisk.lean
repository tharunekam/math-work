import QueueProductDisk
import QueuePhysicalProducts

noncomputable section
namespace WastlundQueuePhysicalSubdisk
open WastlundQueueHoldingProducts WastlundQueuePhysicalProducts WastlundQueueProductDisk
open WastlundGhostPhysicalTriangle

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

theorem normalized {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (u : ℂ) (hu : 4*(k:ℝ)*‖u‖ ≤ 1) (hz : ‖argument m n k u‖ < ((m:ℝ)*n)/k) :
    registeredIntegralValue k m n (argument m n k u) ≠ 0 := by
  rw [integral_eq_products hk hm hn u hz]
  exact product_nonzero (by omega) hm hn u hu

theorem physical {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ ≤ ((m:ℝ)*n)/(4*(k:ℝ)^2)) :
    registeredIntegralValue k m n z ≠ 0 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let R := ((m:ℝ)*n)/k
  have hR : 0 < R := by dsimp [R]; positivity
  let u := z/(R:ℂ)
  have un : ‖u‖ = ‖z‖/R := by simp [u,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have harg : argument m n k u = z := by
    have h : ((m:ℂ)*n/k) = (R:ℂ) := by simp [R]
    simp only [argument,u,h]
    field_simp [show (R:ℂ) ≠ 0 by exact_mod_cast hR.ne']
  have hsplit : ((m:ℝ)*n)/(4*(k:ℝ)^2) = R/(4*(k:ℝ)) := by
    dsimp [R]
    ring
  rw [hsplit] at hz
  have hk4 : 1 < 4*(k:ℝ) := by
    have : 2 ≤ (k:ℝ) := by exact_mod_cast hk
    linarith
  have hsmall : 4*(k:ℝ)*‖u‖ ≤ 1 := by
    rw [un,← mul_div_assoc,div_le_iff₀ hR,one_mul,mul_comm]
    exact (le_div_iff₀ (by linarith : 0 < 4*(k:ℝ))).mp hz
  have hdom : ‖argument m n k u‖ < R := by
    rw [harg]
    exact hz.trans_lt (div_lt_self hR hk4)
  rw [←harg]
  exact normalized hk hm hn u hsmall hdom

end WastlundQueuePhysicalSubdisk
