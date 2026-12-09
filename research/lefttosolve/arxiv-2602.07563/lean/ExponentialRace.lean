import Mathlib

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace WastlundExponentialRace

theorem tail {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Ioi x) = ENNReal.ofReal (Real.exp (-(r*x))) := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h : (expMeasure r).real (Ioi x) = Real.exp (-(r*x)) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      ← cdf_eq_real, cdf_expMeasure_eq hr, if_pos hx]
    ring
  rw [← h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem survive {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {x : ℝ} (hx : 0 ≤ x) :
    Measure.pi (fun i => expMeasure (r i)) {v : ι → ℝ | ∀ i, x < v i} =
      ENNReal.ofReal (Real.exp (-((∑ i, r i)*x))) := by
  classical
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) :=
    isProbabilityMeasure_expMeasure (hr i)
  have hs : {v : ι → ℝ | ∀ i, x < v i} = univ.pi (fun _ : ι => Ioi x) := by
    ext v
    simp
  rw [hs, Measure.pi_pi]
  simp_rw [tail (hr _) hx]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum,
    Finset.sum_neg_distrib, Finset.sum_mul]

/-- Given a designated clock, its winning time measure is its rate fraction
times the law of an exponential clock with the total rate. -/
theorem winner {ι : Type*} [Fintype ι] (a : ℝ) (ha : 0 < a)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (s : Set ℝ) (hs : MeasurableSet s) :
    ((expMeasure a).prod (Measure.pi (fun i => expMeasure (r i))))
        {p : ℝ × (ι → ℝ) | p.1 ∈ s ∧ ∀ i, p.1 < p.2 i} =
      ENNReal.ofReal (a/(a+∑ i, r i)) * expMeasure (a+∑ i, r i) s := by
  classical
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) :=
    isProbabilityMeasure_expMeasure (hr i)
  let μ := Measure.pi (fun i => expMeasure (r i))
  let S : Set (ℝ × (ι → ℝ)) := {p | ∀ i, p.1 < p.2 i}
  have hS : MeasurableSet S := by
    dsimp [S]
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_fst
      ((measurable_pi_apply i).comp measurable_snd)
  have hE : MeasurableSet {p : ℝ × (ι → ℝ) | p.1 ∈ s ∧ ∀ i, p.1 < p.2 i} :=
    (measurable_fst hs).inter hS
  let g : ℝ → ℝ≥0∞ := fun x => μ (Prod.mk x ⁻¹' S)
  have hg : Measurable g := measurable_measure_prodMk_left hS
  have hf : Measurable (exponentialPDF a) := by
    exact (measurable_exponentialPDFReal a).ennreal_ofReal
  have htotal : 0 < a + ∑ i, r i := add_pos_of_pos_of_nonneg ha
    (Finset.sum_nonneg fun i _ => (hr i).le)
  have hh (x : ℝ) : exponentialPDF a x * g x =
      ENNReal.ofReal (a/(a+∑ i, r i)) * exponentialPDF (a+∑ i, r i) x := by
    by_cases hx : 0 ≤ x
    · have hgx : g x = _ := survive r hr hx
      rw [hgx, exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (mul_nonneg ha.le (Real.exp_nonneg _)),
        ← ENNReal.ofReal_mul (div_nonneg ha.le htotal.le)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      have he : -(a*x) + -((∑ i, r i)*x) = -((a+∑ i, r i)*x) := by ring
      rw [he, ← mul_assoc, div_mul_cancel₀ _ htotal.ne']
    · simp [exponentialPDF_of_neg (lt_of_not_ge hx)]
  rw [Measure.prod_apply hE]
  calc
    _ = ∫⁻ x, s.indicator g x ∂expMeasure a := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ s
      · simp [hx, g, μ, S, Set.preimage]
      · simp [hx, Set.preimage]
    _ = ∫⁻ x in s, g x ∂expMeasure a := lintegral_indicator hs _
    _ = ∫⁻ x in s, exponentialPDF a x * g x := by
      change (∫⁻ x in s, g x ∂volume.withDensity (exponentialPDF a)) = _
      exact setLIntegral_withDensity_eq_lintegral_mul₀ hf.aemeasurable hg.aemeasurable hs
    _ = ∫⁻ x in s, ENNReal.ofReal (a/(a+∑ i, r i)) * exponentialPDF (a+∑ i, r i) x :=
      lintegral_congr hh
    _ = _ := by
      rw [lintegral_const_mul']
      change _ = _ * volume.withDensity (exponentialPDF (a+∑ i, r i)) s
      rw [withDensity_apply _ hs]
      all_goals exact ENNReal.ofReal_ne_top

end WastlundExponentialRace
