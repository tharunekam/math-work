import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators

namespace E138Regularity.GowersIndicatorTransfer

/-- A two-sided finite test on the original independent bounded signs.
The test may be any finite set of sites, in particular any ordinary AP
whose location is selected later by the published partition theorem. -/
theorem genuine_finite_site_tail {I Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : I → Ω → ℝ) (indep : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ)
    (unit : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    (S : Finset I) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ S, (X i ω - ∫ v, X i v ∂μ)|} ≤
      2 * exp (-t ^ 2 / (2 * (S.card : ℝ))) := by
  let Y (i : I) (ω : Ω) := X i ω - ∫ v, X i v ∂μ
  have cent : iIndepFun Y μ := indep.comp
    (fun i (x : ℝ) => x - ∫ v, X i v ∂μ) (fun _ => measurable_id.sub_const _)
  have sites (i : I) : HasSubgaussianMGF (Y i) 1 μ := by
    have sg := hasSubgaussianMGF_of_mem_Icc (meas i) (unit i)
    have radius : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      apply NNReal.coe_injective
      norm_num [Real.norm_eq_abs]
    rw [radius] at sg
    exact sg
  let U (ω : Ω) := ∑ i ∈ S, Y i ω
  have sumSG : HasSubgaussianMGF U (S.card : ℝ≥0) μ := by
    have h := HasSubgaussianMGF.sum_of_iIndepFun (c := fun _ => 1) (s := S) cent (fun i _ => sites i)
    simpa [U] using h
  have upper := sumSG.measure_ge_le ht
  have lower := sumSG.neg.measure_ge_le ht
  have cover : {ω | t ≤ |U ω|} ⊆ {ω | t ≤ U ω} ∪ {ω | t ≤ (-U) ω} := by
    intro ω hω
    change t ≤ |U ω| at hω
    rcases le_total 0 (U ω) with h | h
    · exact Or.inl (by rwa [abs_of_nonneg h] at hω)
    · exact Or.inr (by simpa [abs_of_nonpos h] using hω)
  change μ.real {ω | t ≤ |U ω|} ≤ _
  calc
    _ ≤ μ.real ({ω | t ≤ U ω} ∪ {ω | t ≤ (-U) ω}) := measureReal_mono cover
    _ ≤ μ.real {ω | t ≤ U ω} + μ.real {ω | t ≤ (-U) ω} := measureReal_union_le _ _
    _ ≤ _ := by simpa [two_mul] using add_le_add upper lower

/-- Registered coefficient 6 in the simultaneous finite test. -/
theorem genuine_six_root_log_tail {I Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : I → Ω → ℝ) (indep : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ)
    (unit : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    (S : Finset I) (occupied : S.Nonempty) {L : ℝ} (hL : 0 ≤ L) :
    μ.real {ω | 6 * √((S.card : ℝ) * L) ≤ |∑ i ∈ S, (X i ω - ∫ v, X i v ∂μ)|} ≤
      2 * exp (-18 * L) := by
  have hS : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr occupied
  have root := Real.sq_sqrt (mul_nonneg hS.le hL)
  have score : -(6 * √((S.card : ℝ) * L)) ^ 2 / (2 * S.card) = -18 * L := by
    apply (div_eq_iff (by positivity)).2
    nlinarith only [root]
  have h := genuine_finite_site_tail μ X indep meas unit S
    (t := 6 * √((S.card : ℝ) * L)) (by positivity)
  rwa [score] at h

end E138Regularity.GowersIndicatorTransfer
