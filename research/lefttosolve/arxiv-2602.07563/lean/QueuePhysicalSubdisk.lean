import QueueProductOrigin
import QueuePhysicalProducts

noncomputable section
namespace WastlundQueuePhysicalSubdisk
open WastlundQueueHoldingProducts WastlundQueuePhysicalProducts WastlundQueueProductDisk
open WastlundGhostPhysicalTriangle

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
