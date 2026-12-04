import QueuePhysicalCenteredBounds
import QueuePhysicalEnergy
import QueuePhysicalDeathPolynomial
import QueueDimensionTranspose

noncomputable section
open scoped BigOperators
namespace WastlundQueueLongDimension
open WastlundQueueScaledDeathRow WastlundQueueActualCentered WastlundQueuePhysicalCenteredBounds
open WastlundQueueEnergyRadius WastlundQueueMomentUnits
open WastlundGhostPhysicalTriangle

/-- Whole-disk theorem on a sorted board with an explicit, all-rank height. -/
theorem sorted {m n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (hsort : n ≤ m)
    (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ m) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    registeredIntegralValue k m n z ≠ 0 := by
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
  let e := energy m n k z
  have hen : (∑ i ∈ Finset.range k, (e (i+1))^2) ≤ 8000/(k:ℝ) := by
    simpa only [e,energy,Nat.add_sub_cancel] using WastlundQueuePhysicalEnergy.actual z hk0 hm hn hsort thin hz
  have hmean : ‖r m n k z k‖/(k:ℝ) ≤ e k := le_max_right _ _
  obtain ⟨hne,hsmall⟩ := terminal hk0 e (r m n k z k) w hw.le small hmean hen
  have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  apply (WastlundQueuePhysicalDeathPolynomial.nonzero_iff hk hm hn z hz).mpr
  rw [polynomial_eq (hk0.trans hm) hk0]
  have hwc : (k:ℂ)/m=(w:ℂ) := by unfold w; push_cast; rfl
  rw [hwc]
  apply WastlundQueueTerminalTranslation.nonzero_of_center k (by omega) (w:ℂ) (r m n k z k) hw' hne
    (radius k e k) (WastlundQueueEnergyRadius.positive hk0 e k).le (v m n k z k)
  · exact base hk0 hm hn hz k le_rfl
  · exact first_center hk0 hm hn hz k le_rfl
  · exact all_degrees z hk0 hm hn thin hz k le_rfl
  · exact hsmall

/-- The matching integral throughout its conjectured disk, for either
dimension at least 18000 times k times the square root of k. -/
theorem integral {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ (max m n:ℕ))
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) : registeredIntegralValue k m n z ≠ 0 := by
  rcases le_total n m with h | h
  · rw [max_eq_left h] at hsize
    exact sorted hk hn h hsize z hz
  · rw [max_eq_right h] at hsize
    rw [WastlundQueueDimensionTranspose.integral_transpose k m n z]
    exact sorted hk hm h hsize z (by simpa only [mul_comm (n:ℝ)] using hz)

end WastlundQueueLongDimension
