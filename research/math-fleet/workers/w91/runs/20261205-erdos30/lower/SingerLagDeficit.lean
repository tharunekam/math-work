import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

open MeasureTheory Set
open scoped BigOperators

namespace W91.SingerLagDeficit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Centered smoothing does not decrease the expected deficit at a fixed raw site. -/
theorem deficit_le_smoothed [IsProbabilityMeasure μ] (U : Ω → ℝ) (hU : Integrable U μ)
    (hcenter : (∫ z, U z ∂μ)=0) (c x : ℝ) :
    max (c-x) 0 ≤ ∫ z, max (c-x-U z) 0 ∂μ := by
  have hi : Integrable (fun z => c-x-U z) μ := (integrable_const _).sub hU
  apply max_le
  · calc
      c-x = ∫ z, c-x-U z ∂μ := by
        rw [integral_sub (integrable_const _) hU, hcenter, sub_zero]
        simp
      _ ≤ _ := integral_mono hi hi.pos_part (fun _ => le_max_left _ _)
  · exact integral_nonneg (fun _ => le_max_right _ _)

/-- Expected total deficit for the first s stationary gaps. The hypotheses
allow nonidentical laws when they share the same one-gap bound. -/
theorem sum_cost_le {ι : Type*} (S : Finset ι) (d : ι → Ω → ℝ) (α : ℝ)
    (hi : ∀ i ∈ S, Integrable (d i) μ) (hb : ∀ i ∈ S, (∫ x, d i x ∂μ) ≤ α) :
    (∫ x, ∑ i ∈ S, d i x ∂μ) ≤ (S.card : ℝ)*α := by
  rw [integral_finsetSum S hi]
  calc
    _ ≤ ∑ _ ∈ S, α := Finset.sum_le_sum hb
    _ = _ := by simp [nsmul_eq_mul]

/-- One deficit budget controls both the probability below c and the expected
shortfall below c, with the distinct sharp denominators A−c and A. -/
theorem short_lag_bounds (Y d : Ω → ℝ) (hY : Measurable Y) (hd : Integrable d μ)
    {A c budget : ℝ} (hc : 0 ≤ c) (hcA : c < A)
    (hypos : ∀ᵐ z ∂μ, 0 ≤ Y z) (hdpos : ∀ᵐ z ∂μ, 0 ≤ d z)
    (hlower : ∀ᵐ z ∂μ, A ≤ Y z+d z) (hcost : (∫ z, d z ∂μ) ≤ budget) :
    μ.real {z | Y z ≤ c} ≤ budget/(A-c) ∧
      (∫ z, max (c-Y z) 0 ∂μ) ≤ (c/A)*budget := by
  have hA : 0 < A := hc.trans_lt hcA
  let S := {z | Y z ≤ c}
  have hS : MeasurableSet S := measurableSet_le hY measurable_const
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr hcA)).mpr
    have hbound : (∫ z, S.indicator (fun _ => A-c) z ∂μ) ≤ ∫ z, d z ∂μ := by
      refine integral_mono_of_nonneg ?_ hd ?_
      · exact Filter.Eventually.of_forall (fun z => by
          by_cases hs : z ∈ S
          · rw [indicator_of_mem hs]
            exact sub_nonneg.mpr hcA.le
          · simpa only [indicator_of_notMem hs, Pi.zero_apply] using (le_refl (0:ℝ)))
      · filter_upwards [hlower, hdpos] with z hz hd₀
        by_cases hs : z ∈ S
        · rw [indicator_of_mem hs]
          change Y z ≤ c at hs
          linarith
        · simpa only [indicator_of_notMem hs] using hd₀
    simpa only [integral_indicator_const _ hS, smul_eq_mul] using hbound.trans hcost
  · have hpoint : (fun z => max (c-Y z) 0) ≤ᵐ[μ] fun z => (c/A)*d z := by
      filter_upwards [hypos, hdpos, hlower] with z hy hd₀ hz
      calc
        max (c-Y z) 0 ≤ (c*d z)/A := by
          apply max_le
          · apply (le_div_iff₀ hA).mpr
            nlinarith [mul_nonneg (sub_nonneg.mpr hcA.le) hy,
              mul_le_mul_of_nonneg_left hz hc]
          · positivity
        _ = (c/A)*d z := by ring
    calc
      _ ≤ ∫ z, (c/A)*d z ∂μ := integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun _ => le_max_right _ _))
        (hd.const_mul _) hpoint
      _ ≤ (c/A)*budget := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hcost (div_nonneg hc hA.le)

end W91.SingerLagDeficit
