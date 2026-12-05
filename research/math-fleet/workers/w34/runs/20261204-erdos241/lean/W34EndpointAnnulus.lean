import W34MellinBudget

/-! The two-sided annulus estimate from the quartic minimizer's endpoint competitors. -/

noncomputable section

open MeasureTheory Set
open scoped Interval
open W34MellinCauchy W34EndpointVariation W34QuarticMixture W34MellinBudget

namespace W34EndpointAnnulus

theorem annulus_loss_le (G : ℝ → ℝ) (hG : Continuous G)
    (hi : Integrable fun t : ℝ => G t ^ 4) {B R : ℝ} (hB : 0 ≤ B) (hBR : B ≤ R) (h : ℝ) :
    (∫ x in B..R, (G x ^ 4 + G (-x) ^ 4)*endpointLoss (x*h)) ≤ loss G h := by
  let F : ℝ → ℝ := fun t => G t ^ 4 * endpointLoss (h*t)
  have hFc : Continuous F := by dsimp [F]; unfold endpointLoss; fun_prop
  have hFi : Integrable F := by
    apply (hi.sub (moment_integrable G hG hi h)).congr
    apply Filter.Eventually.of_forall
    intro t
    dsimp [F, endpointLoss, mask]
    ring
  have hFp (t : ℝ) : 0 ≤ F t := mul_nonneg (by positivity) (endpointLoss_nonneg _)
  have he : (∫ x in B..R, (G x ^ 4 + G (-x) ^ 4)*endpointLoss (x*h)) =
      (∫ x in B..R, F x) + (∫ t in -R..-B, F t) := by
    have hneg : IntervalIntegrable (fun t : ℝ => F (-t)) volume B R :=
      (hFc.comp continuous_neg).intervalIntegrable B R
    rw [← intervalIntegral.integral_comp_neg F,
      ← intervalIntegral.integral_add (hFc.intervalIntegrable B R) hneg]
    apply intervalIntegral.integral_congr
    intro x _
    simp [F, endpointLoss, mul_neg, Real.cos_neg, mul_comm x h, add_mul]
  have hc : 0 ≤ ∫ x in -B..B, F x :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hFp t)
  have hfull : (∫ t in -R..R, F t) ≤ loss G h := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hFi (Filter.Eventually.of_forall hFp)
  have hsum :
      (∫ x in -R..-B, F x) + (∫ x in -B..B, F x) + (∫ x in B..R, F x) =
      ∫ x in -R..R, F x := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable (-R) (-B)) (hFc.intervalIntegrable (-B) B)]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable (-R) B) (hFc.intervalIntegrable B R)
  rw [he]
  linarith only [hsum, hc, hfull]

theorem annulus_from_endpoint_competitors (G : ℝ → ℝ) (hG : Continuous G) (hn : ∀ t, 0 ≤ G t)
    (hi : Integrable fun t : ℝ => G t ^ 4)
    (hmin : ∀ h : ℝ, 0 < h → ∀ e : ℝ, 0 < e → e ≤ 1 → energy G ≤ ∫ t : ℝ,
      ((1-e)*G t + e*(G ((1+h)⁻¹*t) * mask (h*((1+h)⁻¹*t))))^4)
    {T B R u v : ℝ} (hT : 2 ≤ T) (hB : 0 < B) (hBR : B < R)
    (hRu : R*T⁻¹ ≤ u) (huv : u ≤ v) (hvB : v ≤ B*(2:ℝ)⁻¹) :
    (∫ w in u..v, endpointLoss w / w^2) *
      ((∫ t in B..R, G t ^ 2) + (∫ t in -R..-B, G t ^ 2))^2 ≤
      Real.log (R/B) * energy G * Real.log T / 2 := by
  have hTp : 0 < T := by linarith
  have ha : 0 < T⁻¹ := inv_pos.mpr hTp
  have hab : T⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) hT
  have hLp (h : ℝ) : 0 ≤ loss G h :=
    integral_nonneg (fun t => mul_nonneg (show 0 ≤ G t^4 by positivity) (endpointLoss_nonneg _))
  have hLb := reciprocal_log_budget (loss G) (continuous_loss G hG hi) hLp (energy G) T hT
    (fun h hh => endpoint_loss_of_mixture_min G hG hn hi hh (hmin h hh))
  let F : ℝ → ℝ → ℝ := fun h x => (G x ^ 4 + G (-x) ^ 4) * endpointLoss (x*h)
  have hFc : Continuous (Function.uncurry F) := by
    dsimp [Function.uncurry, F, endpointLoss]
    fun_prop
  have hFt : Continuous (fun h => ∫ x in B..R, F h x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc B R
  have hqt {L : ℝ → ℝ} (hL : Continuous L) :
      IntervalIntegrable (fun h => L h / h^2) volume T⁻¹ (2:ℝ)⁻¹ := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact hL.continuousOn.div (continuous_id.pow 2).continuousOn
      (fun h hh => pow_ne_zero 2 (ne_of_gt (ha.trans_le hh.1)))
  have hs : (∫ h in T⁻¹..(2:ℝ)⁻¹, (∫ x in B..R, F h x) / h^2) ≤
      ∫ h in T⁻¹..(2:ℝ)⁻¹, loss G h / h^2 := by
    apply intervalIntegral.integral_mono_on hab (hqt hFt) (hqt (continuous_loss G hG hi))
    exact fun h _ => div_le_div_of_nonneg_right (annulus_loss_le G hG hi hB.le hBR.le h) (sq_nonneg _)
  have hE : (∫ h in T⁻¹..(2:ℝ)⁻¹, (∫ x in B..R,
      ((G x^2)^2+(G (-x)^2)^2)*endpointLoss (x*h))/h^2) ≤ energy G*Real.log T/4 := by
    simp only [← pow_mul, Nat.reduceMul]
    change (∫ h in T⁻¹..(2:ℝ)⁻¹, (∫ x in B..R, F h x)/h^2) ≤ _
    linarith
  have hh := endpoint_window_from_budget (fun t => G t^2) (hG.pow 2)
    hB hBR ha hab hRu huv hvB hE
  calc
    _ ≤ _ := hh
    _ = _ := by ring

end W34EndpointAnnulus
