import W34MellinDyadic

/-! The endpoint loss has exact positive-half-line Mellin mass π. -/

noncomputable section

open MeasureTheory Set Real Filter
open scoped Interval Topology
open W34MellinCauchy W34MellinKernel W34MellinDyadic

namespace W34MellinMass

theorem kernel_integrableOn : IntegrableOn kernel (Ioi (0:ℝ)) := by
  have hnear : IntegrableOn kernel (Ioc (0:ℝ) 1) :=
    (kernel_continuous.intervalIntegrable 0 1).1
  have hfar : IntegrableOn kernel (Ioi (1:ℝ)) := by
    apply (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) zero_lt_one).mono'
      kernel_continuous.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hp : (0:ℝ) < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonnegative x), kernel_eq_loss hp.ne',
      Real.rpow_neg hp.le, Real.rpow_two, ← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (abs_nonneg _)) (sq_nonneg _)
  apply (hnear.union hfar).mono_set
  intro x hx
  rcases le_or_gt x 1 with hx' | hx'
  · exact Or.inl ⟨hx, hx'⟩
  · exact Or.inr hx'

theorem periodKernel_bound {n x : ℝ} (hn : 0 < n) (hx : 0 < x) (hx' : x ≤ n/2) :
    periodKernel n x ≤ (π/2)^2 * kernel x := by
  have h0 : 0 < π*x/n := by positivity
  have h1 : π*x/n ≤ π/2 := (div_le_iff₀ hn).2
    (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx')])
  have h2 : 2/π ≤ Real.sinc (π*x/n) := by
    rw [Real.sinc_of_ne_zero h0.ne', le_div_iff₀ h0]
    exact Real.mul_le_sin h0.le h1
  have hs : 0 < Real.sinc (π*x/n) := sinc_pos_up_to_half_pi h0.le h1
  have hprod : 1 ≤ (π/2) * Real.sinc (π*x/n) := by
    calc
      (1:ℝ) = (π/2)*(2/π) := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsq : 1 ≤ (π/2)^2 * Real.sinc (π*x/n)^2 := by
    rw [← mul_pow]
    nlinarith only [hprod, sq_nonneg ((π/2)*Real.sinc (π*x/n)-1)]
  unfold periodKernel
  rw [div_le_iff₀ (sq_pos_of_pos hs)]
  calc
    kernel x ≤ ((π/2)^2 * Real.sinc (π*x/n)^2) * kernel x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (kernel_nonnegative x)
    _ = _ := by ring

theorem cutoff_tendsto (x : ℝ) :
    Tendsto (fun j : ℕ => (Ioc 0 ((2:ℝ)^j/2)).indicator (periodKernel ((2:ℝ)^j)) x)
      atTop (𝓝 ((Ioi 0).indicator kernel x)) := by
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx)]
    have hN := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    have he : ∀ᶠ j : ℕ in atTop, 2*x ≤ (2:ℝ)^j := hN.eventually_ge_atTop (2*x)
    have hz : Tendsto (fun j : ℕ => π*x/(2:ℝ)^j) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => π*x) atTop (𝓝 (π*x))).mul
          (tendsto_inv_atTop_zero.comp hN))
    have hl : Tendsto (fun j : ℕ => Real.sinc (π*x/(2:ℝ)^j)^2) atTop (𝓝 1) := by
      simpa only [Function.comp_apply, Pi.pow_apply, Real.sinc_zero, one_pow] using (Real.continuous_sinc.continuousAt.tendsto.comp hz).pow 2
    have hr : Tendsto (fun j : ℕ => periodKernel ((2:ℝ)^j) x) atTop (𝓝 (kernel x)) := by
      have hh := (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => kernel x) atTop (𝓝 (kernel x))).div hl one_ne_zero
      change Tendsto (fun j : ℕ => kernel x / Real.sinc (π*x/(2:ℝ)^j)^2)
        atTop (𝓝 (kernel x / 1)) at hh
      simpa only [periodKernel, div_one] using hh
    apply hr.congr'
    filter_upwards [he] with j hj
    exact (indicator_of_mem (show x ∈ Ioc 0 ((2:ℝ)^j/2) from ⟨hx, by linarith⟩) _).symm
  · have hc : ∀ j : ℕ, x ∉ Ioc 0 ((2:ℝ)^j/2) := fun j hj => hx hj.1
    have heq : (fun j : ℕ => (Ioc 0 ((2:ℝ)^j/2)).indicator (periodKernel ((2:ℝ)^j)) x) =
        fun _ => (0:ℝ) := by
      funext j
      exact indicator_of_notMem (hc j) _
    rw [heq, indicator_of_notMem (show x ∉ Ioi 0 from hx)]
    exact tendsto_const_nhds

theorem kernel_mass : (∫ x in Ioi (0:ℝ), kernel x) = π := by
  let F : ℕ → ℝ → ℝ := fun j => (Ioc 0 ((2:ℝ)^j/2)).indicator (periodKernel ((2:ℝ)^j))
  let g : ℝ → ℝ := (Ioi 0).indicator kernel
  have hg : Integrable g := kernel_integrableOn.integrable_indicator measurableSet_Ioi
  have hdom : ∀ j : ℕ, ∀ᵐ x : ℝ, ‖F j x‖ ≤ (π/2)^2 * g x := by
    intro j
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ Ioc 0 ((2:ℝ)^j/2)
    · have hnp : 0 ≤ periodKernel ((2:ℝ)^j) x := div_nonneg (kernel_nonnegative _) (sq_nonneg _)
      simp only [F, g, indicator_of_mem hx, indicator_of_mem (show x ∈ Ioi 0 from hx.1),
        Real.norm_eq_abs, abs_of_nonneg hnp]
      exact periodKernel_bound (by positivity) hx.1 hx.2
    · rw [show F j x = 0 from indicator_of_notMem hx _, norm_zero]
      apply mul_nonneg (sq_nonneg _)
      by_cases hp : x ∈ Ioi (0:ℝ)
      · simpa only [g, indicator_of_mem hp] using kernel_nonnegative x
      · simp only [g, indicator_of_notMem hp, le_refl]
  have hmeas (j : ℕ) : AEStronglyMeasurable (F j) volume := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ measurableSet_Ioc
    unfold periodKernel
    exact kernel_continuous.measurable.div (by fun_prop)
  have hconv := tendsto_integral_of_dominated_convergence (fun x => (π/2)^2*g x)
    hmeas (hg.const_mul _) hdom (Filter.Eventually.of_forall cutoff_tendsto)
  have hF (j : ℕ) : (∫ x, F j x) = π := by
    change (∫ x, (Ioc 0 ((2:ℝ)^j/2)).indicator (periodKernel ((2:ℝ)^j)) x) = _
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
    exact dyadic_integral j
  have hh : (∫ x, g x) = π := by
    apply tendsto_nhds_unique hconv
    simpa only [hF] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => π) atTop (𝓝 π))
  simpa only [g, integral_indicator measurableSet_Ioi] using hh

end W34MellinMass
