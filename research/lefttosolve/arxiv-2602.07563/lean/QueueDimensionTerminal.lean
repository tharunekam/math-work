import QueueEnergyRadius
import QueueScaledDeathRow

noncomputable section
open scoped BigOperators
namespace WastlundQueueDimensionTerminal
open WastlundQueueScaledDeathRow WastlundQueueEnergyRadius

theorem thickness {m k : ℕ} (hk : 2 ≤ k) (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ m) :
    k < m ∧ (k:ℝ)/m ≤ 1/30 ∧ 18000*Real.sqrt (k:ℝ)*((k:ℝ)/m) ≤ 1 := by
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hroot : (1:ℝ) ≤ Real.sqrt (k:ℝ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hk'.le]
    linarith
  have hlarge : 18000*(k:ℝ) ≤ m := by
    apply le_trans _ hsize
    nlinarith only [mul_le_mul_of_nonneg_left hroot (show 0 ≤ 18000*(k:ℝ) by positivity)]
  have hm : k < m := by exact_mod_cast (show (k:ℝ) < m by linarith)
  have hm' : (0:ℝ) < m := by exact_mod_cast hk0.trans hm
  let w : ℝ := (k:ℝ)/m
  have hw : 0 < w := div_pos hk' hm'
  have thin : w ≤ 1/30 := (div_le_iff₀ hm').mpr (by linarith)
  have small : 18000*Real.sqrt (k:ℝ)*w ≤ 1 := by
    dsimp only [w]
    rw [←mul_div_assoc,div_le_one hm']
    linarith
  exact ⟨hm,thin,small⟩

theorem from_bounds {m n k : ℕ} (hk : 2 ≤ k) (hm : k < m) (hn : k ≤ n) (z : ℂ)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (e : ℕ → ℝ)
    (hen : (∑ i ∈ Finset.range k, (e (i+1))^2) ≤ 8000/(k:ℝ))
    (hmean : ‖r m n k z k‖/(k:ℝ) ≤ e k)
    (degrees : ∀ j ≤ k, ‖WastlundQueueBinomialTranslation.tr (-r m n k z k) j (v m n k z k)‖ ≤
      (j.factorial:ℝ)*(radius k e k)^j)
    (small : 18000*Real.sqrt (k:ℝ)*((k:ℝ)/m) ≤ 1) :
    WastlundQueueDeathPolynomial.polynomial m n k z 1 k ≠ 0 := by
  let w : ℝ := (k:ℝ)/m
  have hk0 : 0 < k := by omega
  have hw : 0 < w := div_pos (by exact_mod_cast hk0) (by exact_mod_cast (hk0.trans hm))
  obtain ⟨hne,hsmall⟩ := terminal hk0 e (r m n k z k) w hw.le small hmean hen
  have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [polynomial_eq (hk0.trans hm) hk0]
  have hwc : (k:ℂ)/m=(w:ℂ) := by unfold w; push_cast; rfl
  rw [hwc]
  apply WastlundQueueTerminalTranslation.nonzero_of_center k (by omega) (w:ℂ) (r m n k z k) hw' hne
    (radius k e k) (WastlundQueueEnergyRadius.positive hk0 e k).le (v m n k z k)
  · exact base hk0 hm hn hz k le_rfl
  · exact first_center hk0 hm hn hz k le_rfl
  · exact degrees
  · exact hsmall

end WastlundQueueDimensionTerminal
