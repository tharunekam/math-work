import CubeHolder

noncomputable section
open Set MeasureTheory

namespace W589

private theorem cube_mean_le_lp {p q : ℝ} (hpq : p.HolderConjugate q)
    {f : Space → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (hne : cube.Nonempty) :
    (∫ x in cube, f x) ≤ (∫ x in cube, (f x)^p)^(1/p) := by
  classical
  letI : IsFiniteMeasure (volume.restrict cube) :=
    ⟨by simp [Measure.restrict_apply_univ, cube_volume]⟩
  obtain ⟨m, _, hm⟩ := cube_compact.exists_isMaxOn hne hf.norm.continuousOn
  have hp : MemLp f (ENNReal.ofReal p) (volume.restrict cube) := by
    apply MemLp.of_bound hf.aestronglyMeasurable ‖f m‖
    filter_upwards [ae_restrict_mem (μ := volume) cube_compact.measurableSet] with z hz
    exact hm hz
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict cube)
    (f := f) (g := fun _ : Space => (1 : ℝ)) hpq
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall (fun _ => zero_le_one))
    hp (memLp_const 1)
  have hunit : (∫ _ : Space in cube, (1 : ℝ)) = 1 := by
    simp [setIntegral_const, measureReal_def, cube_volume]
  simpa only [mul_one, Real.one_rpow, hunit] using h

theorem cube_holder_two {g : Space → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hne : cube.Nonempty) :
    (∫ x in cube, g x) ≤ Real.sqrt (∫ x in cube, (g x)^2) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    apply Real.holderConjugate_iff.mpr
    constructor <;> norm_num
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using cube_mean_le_lp hpq hg hg0 hne

theorem cube_five_thirds_le_two {g : Space → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hne : cube.Nonempty) :
    (∫ x in cube, (g x)^(5/3 : ℝ))^(3/5 : ℝ) ≤ Real.sqrt (∫ x in cube, (g x)^2) := by
  have hpq : (6/5 : ℝ).HolderConjugate 6 := by
    apply Real.holderConjugate_iff.mpr
    constructor <;> norm_num
  have hcont : Continuous (fun x : Space => (g x)^(5/3 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 5/3)).comp hg
  have hl := cube_mean_le_lp hpq hcont (fun x => Real.rpow_nonneg (hg0 x) _) hne
  have hid (x : Space) : ((g x)^(5/3 : ℝ))^(6/5 : ℝ) = (g x)^2 := by
    rw [← Real.rpow_mul (hg0 x), show (5/3 : ℝ)*(6/5) = 2 by norm_num, Real.rpow_two]
  change (∫ x in cube, (g x)^(5/3 : ℝ)) ≤ (∫ x in cube, ((g x)^(5/3 : ℝ))^(6/5 : ℝ))^(1/(6/5:ℝ)) at hl
  simp_rw [hid] at hl
  have hnon : 0 ≤ ∫ x in cube, (g x)^(5/3 : ℝ) :=
    integral_nonneg (fun x => Real.rpow_nonneg (hg0 _) _)
  have hsq : 0 ≤ ∫ x in cube, (g x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  calc
    _ ≤ ((∫ x in cube, (g x)^2)^(1/(6/5:ℝ)))^(3/5:ℝ) :=
      Real.rpow_le_rpow hnon hl (by norm_num)
    _ = _ := by rw [←Real.rpow_mul hsq, Real.sqrt_eq_rpow]; norm_num

end W589
