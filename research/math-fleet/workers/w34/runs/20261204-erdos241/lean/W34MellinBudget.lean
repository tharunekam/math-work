import W34QuarticMixture

/-! Integration of the endpoint variational bound on a finite interval of reciprocal scales. -/

noncomputable section

open MeasureTheory Set
open scoped Interval
open W34MellinCauchy W34EndpointVariation

namespace W34MellinBudget

theorem continuous_loss (G : ℝ → ℝ) (hG : Continuous G)
    (hi : Integrable fun t : ℝ => G t ^ 4) : Continuous (loss G) := by
  unfold loss
  apply continuous_of_dominated (bound := fun t : ℝ => G t ^ 4) _ _ hi
  · intro h
    apply Continuous.aestronglyMeasurable
    unfold endpointLoss
    fun_prop
  · intro h
    apply Filter.Eventually.of_forall
    intro t
    have hp : 0 ≤ G t ^ 4 * endpointLoss (h*t) :=
      mul_nonneg (by positivity) (endpointLoss_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_of_le_one_right (by positivity) (by unfold endpointLoss; linarith [abs_nonneg (Real.cos (Real.pi*(h*t)))])
  · apply Filter.Eventually.of_forall
    intro t
    unfold endpointLoss
    fun_prop

theorem reciprocal_change (L : ℝ → ℝ) (hL : Continuous L)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, L t / t ^ 2) = ∫ u in b⁻¹..a⁻¹, L u⁻¹ := by
  have hn (x : ℝ) (hx : x ∈ uIcc a b) : x ≠ 0 := by
    rw [uIcc_of_le hab] at hx
    exact (ha.trans_le hx.1).ne'
  have hd (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using (hasDerivAt_inv (hn x hx))
  have hdc : ContinuousOn (fun x : ℝ => -(x^2)⁻¹) (uIcc a b) :=
    ((continuous_id.pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero 2 (hn x hx))).neg
  have hlc : ContinuousOn (fun x : ℝ => L x⁻¹) ((fun t : ℝ => t⁻¹) '' uIcc a b) := by
    apply hL.comp_continuousOn
    apply continuousOn_id.inv₀
    rintro x ⟨t, ht, rfl⟩
    exact inv_ne_zero (hn t ht)
  have hs := intervalIntegral.integral_comp_mul_deriv' hd hdc hlc
  have he : (∫ t in a..b, ((fun x : ℝ => L x⁻¹) ∘ (fun x : ℝ => x⁻¹)) t * (-(t^2)⁻¹)) =
      -(∫ t in a..b, L t / t^2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    simp [Function.comp_apply, div_eq_mul_inv]
  rw [he] at hs
  rw [intervalIntegral.integral_symm a⁻¹ b⁻¹]
  linarith

theorem reciprocal_log_budget (L : ℝ → ℝ) (hL : Continuous L) (hn : ∀ h, 0 ≤ L h)
    (c T : ℝ) (hT : 2 ≤ T)
    (hb : ∀ h : ℝ, 0 < h → 3*L (h/(1+h))+(1+h)*L h ≤ h*c) :
    4*(∫ h in T⁻¹..(2:ℝ)⁻¹, L h / h^2) ≤ c*Real.log T := by
  have hTp : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  let f : ℝ → ℝ := fun x => L x⁻¹
  have hfi {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact hL.comp_continuousOn (continuousOn_id.inv₀ (fun x hx => (ha.trans_le hx.1).ne'))
  have hshift : IntervalIntegrable (fun x : ℝ => f (x+1)) volume 1 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT1
    apply hL.comp_continuousOn
    apply (continuous_id.add continuous_const).continuousOn.inv₀
    intro x hx
    have hx' := hx.1
    dsimp
    linarith
  have hinvi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT1
    exact continuousOn_id.inv₀ (fun x hx => ne_of_gt ((by norm_num : (0:ℝ)<1).trans_le hx.1))
  have hsum : (∫ x in 1..T, 3*f (x+1)+f x) ≤ ∫ x in 1..T, c*x⁻¹ := by
    apply intervalIntegral.integral_mono_on hT1 ((hshift.const_mul _).add (hfi (by norm_num) hT1))
      (hinvi.const_mul _)
    intro x hx
    have hx' : 0 < x := (by norm_num : (0:ℝ)<1).trans_le hx.1
    have hz : x⁻¹/(1+x⁻¹)=(x+1)⁻¹ := by
      field_simp [hx'.ne', (show x+1 ≠ 0 by linarith)]
    have hv := hb x⁻¹ (inv_pos.mpr hx')
    rw [hz] at hv
    dsimp [f]
    nlinarith only [hv, mul_nonneg (inv_nonneg.mpr hx'.le) (hn x⁻¹)]
  rw [intervalIntegral.integral_add (hshift.const_mul _) (hfi (by norm_num) hT1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_inv_of_pos (by norm_num) hTp,
      div_one] at hsum
  norm_num at hsum
  have hpos : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ f x :=
    Filter.Eventually.of_forall (fun x => hn x⁻¹)
  have h2T : (∫ x in 2..T, f x) ≤ ∫ x in 2..T+1, f x :=
    intervalIntegral.integral_mono_interval le_rfl hT (by linarith) (ae_restrict_of_ae hpos)
      (hfi (by norm_num) (by linarith))
  have h1T : (∫ x in 2..T, f x) ≤ ∫ x in 1..T, f x :=
    intervalIntegral.integral_mono_interval (by norm_num) hT le_rfl (ae_restrict_of_ae hpos)
      (hfi (by norm_num) hT1)
  rw [reciprocal_change L hL (inv_pos.mpr hTp) (inv_anti₀ (by norm_num) hT)]
  simp only [inv_inv]
  change 4*(∫ x in 2..T, f x) ≤ _
  linarith

end W34MellinBudget
