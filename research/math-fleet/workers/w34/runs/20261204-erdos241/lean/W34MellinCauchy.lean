import W34MellinIntegral

/-! A logarithmic Cauchy--Schwarz bound on positive and negative frequency intervals. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace W34MellinCauchy

theorem weighted_square_log (f : ℝ → ℝ) (hf : Continuous f)
    {B R : ℝ} (hB : 0 < B) (hBR : B < R) :
    (∫ t in B..R, f t) ^ 2 ≤ Real.log (R / B) * ∫ t in B..R, t * f t ^ 2 := by
  let J := ∫ t in B..R, f t
  let L := Real.log (R / B)
  let K := ∫ t in B..R, t * f t ^ 2
  have hL : 0 < L := Real.log_pos ((one_lt_div hB).2 hBR)
  have hq (v : ℝ) : 2 * v * J ≤ K + v ^ 2 * L := by
    have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume B R := by
      apply ContinuousOn.intervalIntegrable_of_Icc hBR.le
      exact continuousOn_id.inv₀ (fun t ht => ne_of_gt (hB.trans_le ht.1))
    have h1 : IntervalIntegrable (fun t : ℝ => t * f t ^ 2) volume B R :=
      (continuous_id.mul (hf.pow 2)).intervalIntegrable B R
    have h2 : IntervalIntegrable (fun t : ℝ => (2 * v) * f t) volume B R :=
      (continuous_const.mul hf).intervalIntegrable B R
    have h3 : IntervalIntegrable (fun t : ℝ => v ^ 2 * t⁻¹) volume B R :=
      hi.const_mul _
    have hp : 0 ≤ ∫ t in B..R, (t * f t ^ 2 - (2 * v) * f t) + v ^ 2 * t⁻¹ := by
      apply intervalIntegral.integral_nonneg hBR.le
      intro t ht
      have ht' := hB.trans_le ht.1
      have he : (t * f t ^ 2 - (2 * v) * f t) + v ^ 2 * t⁻¹ = (t * f t - v) ^ 2 / t := by
        field_simp [ht'.ne']
        <;> ring
      rw [he]
      exact div_nonneg (sq_nonneg _) ht'.le
    rw [intervalIntegral.integral_add (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hB (hB.trans hBR)] at hp
    dsimp [J, K, L]
    linarith
  let v := J / L
  have hv : v * L = J := div_mul_cancel₀ _ hL.ne'
  change J ^ 2 ≤ L * K
  calc
    J ^ 2 = 2 * (v * L) * J - (v * L) ^ 2 := by rw [hv]; ring
    _ = L * (2 * v * J - v ^ 2 * L) := by ring
    _ ≤ L * K := mul_le_mul_of_nonneg_left (by linarith [hq v]) hL.le

theorem two_sided_square_log (g : ℝ → ℝ) (hg : Continuous g)
    {B R : ℝ} (hB : 0 < B) (hBR : B < R) :
    ((∫ t in B..R, g t) + (∫ t in -R..-B, g t)) ^ 2 ≤
      2 * Real.log (R / B) * ∫ t in B..R, t * (g t ^ 2 + g (-t) ^ 2) := by
  have hneg : Continuous (fun t : ℝ => g (-t)) := hg.comp continuous_neg
  have hc := weighted_square_log (fun t => g t + g (-t)) (hg.add hneg) hB hBR
  rw [intervalIntegral.integral_add (hg.intervalIntegrable B R) (hneg.intervalIntegrable B R),
      intervalIntegral.integral_comp_neg] at hc
  have hpoint : (∫ t in B..R, t * (g t + g (-t)) ^ 2) ≤
      ∫ t in B..R, 2 * (t * (g t ^ 2 + g (-t) ^ 2)) := by
    apply intervalIntegral.integral_mono_on hBR.le
      ((continuous_id.mul ((hg.add hneg).pow 2)).intervalIntegrable B R)
      ((continuous_const.mul (continuous_id.mul ((hg.pow 2).add (hneg.pow 2)))).intervalIntegrable B R)
    intro t ht
    change t * (g t + g (-t)) ^ 2 ≤ 2 * (t * (g t ^ 2 + g (-t) ^ 2))
    nlinarith [mul_nonneg (hB.trans_le ht.1).le (sq_nonneg (g t - g (-t)))]
  rw [intervalIntegral.integral_const_mul] at hpoint
  have hL := (Real.log_pos ((one_lt_div hB).2 hBR)).le
  exact hc.trans ((mul_le_mul_of_nonneg_left hpoint hL).trans_eq (by ring))

def endpointLoss (t : ℝ) : ℝ := 1 - |Real.cos (Real.pi * t)|

theorem endpointLoss_nonneg (t : ℝ) : 0 ≤ endpointLoss t :=
  sub_nonneg.mpr (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

theorem endpoint_window_from_budget (g : ℝ → ℝ) (hg : Continuous g)
    {B R a b u v E : ℝ} (hB : 0 < B) (hBR : B < R)
    (ha : 0 < a) (hab : a ≤ b) (hRu : R * a ≤ u) (huv : u ≤ v) (hvB : v ≤ B * b)
    (hE : (∫ h in a..b,
      (∫ x in B..R, (g x ^ 2 + g (-x) ^ 2) * endpointLoss (x * h)) / h ^ 2) ≤ E) :
    (∫ w in u..v, endpointLoss w / w ^ 2) *
      ((∫ t in B..R, g t) + (∫ t in -R..-B, g t)) ^ 2 ≤ 2 * Real.log (R / B) * E := by
  have hneg : Continuous (fun t : ℝ => g (-t)) := hg.comp continuous_neg
  have hk : Continuous endpointLoss := by unfold endpointLoss; fun_prop
  have hm := W34MellinIntegral.mellin_rectangle (fun x => g x ^ 2 + g (-x) ^ 2)
    endpointLoss ((hg.pow 2).add (hneg.pow 2)) hk
    (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)) endpointLoss_nonneg
    hB hBR.le ha hab hRu huv hvB
  have hC : 0 ≤ ∫ w in u..v, endpointLoss w / w ^ 2 :=
    intervalIntegral.integral_nonneg huv (fun w _ => div_nonneg (endpointLoss_nonneg _) (sq_nonneg _))
  have hL : 0 ≤ 2 * Real.log (R / B) :=
    mul_nonneg (by norm_num) (Real.log_pos ((one_lt_div hB).2 hBR)).le
  calc
    _ ≤ (∫ w in u..v, endpointLoss w / w ^ 2) *
          (2 * Real.log (R / B) * ∫ t in B..R, t * (g t ^ 2 + g (-t) ^ 2)) :=
      mul_le_mul_of_nonneg_left (two_sided_square_log g hg hB hBR) hC
    _ = (2 * Real.log (R / B)) * ((∫ w in u..v, endpointLoss w / w ^ 2) *
          ∫ t in B..R, t * (g t ^ 2 + g (-t) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm.trans hE) hL

end W34MellinCauchy
