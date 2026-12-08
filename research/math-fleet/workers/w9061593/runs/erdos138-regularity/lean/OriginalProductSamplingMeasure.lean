import OriginalBernoulliIndicatorCube
import OriginalFiniteProgressionHoeffding
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace E138Regularity.GowersIndicatorTransfer

noncomputable def actualSiteProbability (f : ℝ) (bounded : |f| ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (siteWeight f b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => site_weight_nonnegative bounded b),
      site_weight_total, ENNReal.ofReal_one])

noncomputable abbrev physicalSamplingMeasure {X : Type*} [Fintype X]
    (F : X → ℝ) (bounded : ∀ i, |F i| ≤ 1) : Measure (X → Bool) :=
  Measure.pi (fun i => (actualSiteProbability (F i) (bounded i)).toMeasure)

theorem physical_sampling_atom {X : Type*} [Fintype X] [DecidableEq X]
    (F : X → ℝ) (bounded : ∀ i, |F i| ≤ 1) (z : X → Bool) :
    (physicalSamplingMeasure F bounded).real {z} = ∏ i, siteWeight (F i) (z i) := by
  change ((Measure.pi (fun i => (actualSiteProbability (F i) (bounded i)).toMeasure)) {z}).toReal = _
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (site_weight_nonnegative (bounded i) (z i))

theorem actual_site_mean {X : Type*} [Fintype X] [DecidableEq X]
    (F : X → ℝ) (bounded : ∀ i, |F i| ≤ 1) (i : X) :
    (∫ z, measuredSign (z i) ∂physicalSamplingMeasure F bounded) = F i := by
  rw [integral_fintype .of_finite]
  simp_rw [physical_sampling_atom, smul_eq_mul]
  simpa using original_indicator_joint_moment F {i}

theorem actual_site_independence {X : Type*} [Fintype X]
    (F : X → ℝ) (bounded : ∀ i, |F i| ≤ 1) :
    iIndepFun (fun (i : X) (z : X → Bool) => measuredSign (z i)) (physicalSamplingMeasure F bounded) :=
  iIndepFun_pi (fun _ => (measurable_of_finite measuredSign).aemeasurable)

/-- The very same physical product measure used in the injective-cube
calculation gives the required concentration on ANY future AP test. -/
theorem actual_sampling_progression_tail {X : Type*} [Fintype X] [DecidableEq X]
    (F : X → ℝ) (bounded : ∀ i, |F i| ≤ 1) (S : Finset X) (nonempty : S.Nonempty)
    {L : ℝ} (positive : 0 ≤ L) :
    (physicalSamplingMeasure F bounded).real
      {z | 6 * √((S.card : ℝ) * L) ≤ |∑ i ∈ S, (measuredSign (z i) - F i)|} ≤
      2 * Real.exp (-18 * L) := by
  have sign_range (b : Bool) : measuredSign b ∈ Set.Icc (-1 : ℝ) 1 := by
    cases b <;> norm_num [measuredSign]
  have h := genuine_six_root_log_tail (physicalSamplingMeasure F bounded)
    (fun i z => measuredSign (z i)) (actual_site_independence F bounded)
    (fun _ => (measurable_of_finite _).aemeasurable)
    (fun i => Filter.Eventually.of_forall (fun z => sign_range (z i))) S nonempty positive
  simpa only [actual_site_mean] using h

end E138Regularity.GowersIndicatorTransfer
