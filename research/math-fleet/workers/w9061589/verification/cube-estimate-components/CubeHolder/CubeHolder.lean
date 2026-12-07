import CubeDefs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory
namespace W589

private theorem homothety_mem {y z : Space} (hy : y ∈ cube) (hz : z ∈ cube)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : y + t • (z - y) ∈ cube := by
  intro i
  change 0 ≤ y i + t * (z i - y i) ∧ y i + t * (z i - y i) ≤ 1
  obtain ⟨y0,y1⟩ := hy i
  obtain ⟨z0,z1⟩ := hz i
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) y0, mul_nonneg ht.1.le z0]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr y1),
      mul_nonneg ht.1.le (sub_nonneg.mpr z1)]

theorem cube_holder_one {f : Space → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hne : cube.Nonempty) :
    (∫ z in cube, f z) ≤ (∫ z in cube, (f z) ^ (5/3 : ℝ)) ^ (3/5 : ℝ) := by
  classical
  letI : IsFiniteMeasure (volume.restrict cube) :=
    ⟨by simp [Measure.restrict_apply_univ, cube_volume]⟩
  obtain ⟨m, _, hm⟩ := cube_compact.exists_isMaxOn hne hf.norm.continuousOn
  have hp : MemLp f (ENNReal.ofReal (5/3 : ℝ)) (volume.restrict cube) := by
    apply MemLp.of_bound hf.aestronglyMeasurable ‖f m‖
    filter_upwards [ae_restrict_mem (μ := volume) cube_compact.measurableSet] with z hz
    exact hm hz
  have hpq : (5/3 : ℝ).HolderConjugate (5/2 : ℝ) := by
    apply Real.holderConjugate_iff.mpr
    constructor <;> norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict cube)
    (f := f) (g := fun _ : Space => (1 : ℝ)) hpq
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall (fun _ => zero_le_one))
    hp (memLp_const 1)
  have hunit : (∫ _ : Space in cube, (1 : ℝ)) = 1 := by
    simp [setIntegral_const, measureReal_def, cube_volume]
  simpa only [mul_one, Real.one_rpow, hunit, show 1/(5/3:ℝ) = 3/5 by norm_num] using h

theorem cube_homothety_pullback {f : Space → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {y : Space} (hy : y ∈ cube) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ z in cube, f (y + t • (z-y))) ≤ (t^3)⁻¹ * ∫ z in cube, f z := by
  classical
  let w : Space := (1-t) • y
  let F : Space → ℝ := cube.indicator f
  have ha (z : Space) : y + t • (z - y) = w + t • z := by
    dsimp [w]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have IF : Integrable F :=
    (hf.continuousOn.integrableOn_compact cube_compact).integrable_indicator cube_compact.measurableSet
  have IF' : Integrable (fun z : Space => F (w+t • z)) := (IF.comp_add_left w).comp_smul ht.1.ne'
  have F0 (x : Space) : 0 ≤ F x := by
    by_cases h : x ∈ cube <;> simp [F, h, hf0]
  calc
    _ = ∫ z in cube, F (w + t • z) := by
      apply setIntegral_congr_fun cube_compact.measurableSet
      intro z hz
      change f (y + t • (z-y)) = F (w + t • z)
      rw [←ha z]
      exact (Set.indicator_of_mem (homothety_mem hy hz ht) f).symm
    _ ≤ ∫ z, F (w + t • z) := setIntegral_le_integral IF'
      (Filter.Eventually.of_forall (fun z => F0 (w+t • z)))
    _ = (t^3)⁻¹ * ∫ z, F (w+z) := by
      simpa [Space, smul_eq_mul] using
        (Measure.integral_comp_smul_of_nonneg volume (fun z : Space => F (w+z)) t (hR := ht.1.le))
    _ = (t^3)⁻¹ * ∫ z in cube, f z := by
      rw [integral_add_left_eq_self F w]
      congr 1
      exact integral_indicator cube_compact.measurableSet

theorem cube_homothety_holder {g : Space → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    {y : Space} (hy : y ∈ cube) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ z in cube, g (y + t • (z-y))) ≤
      t ^ (-(9/5 : ℝ)) * (∫ z in cube, (g z) ^ (5/3 : ℝ)) ^ (3/5 : ℝ) := by
  have hc : Continuous (fun z : Space => g (y + t • (z-y))) := by fun_prop
  have h1 := cube_holder_one hc (fun z => hg0 _) ⟨y,hy⟩
  have hgpow : Continuous (fun z : Space => (g z) ^ (5/3 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 5/3)).comp hg
  have h2 := cube_homothety_pullback hgpow (fun z => Real.rpow_nonneg (hg0 z) _) hy ht
  have h3 : 0 ≤ ∫ z in cube, (g (y + t • (z-y))) ^ (5/3 : ℝ) :=
    integral_nonneg (fun z => Real.rpow_nonneg (hg0 _) _)
  have h4 : 0 ≤ ∫ z in cube, (g z) ^ (5/3 : ℝ) :=
    integral_nonneg (fun z => Real.rpow_nonneg (hg0 _) _)
  have hfactor : ((t^3)⁻¹ : ℝ) ^ (3/5 : ℝ) = t ^ (-(9/5 : ℝ)) := by
    have hexp : ((t^3)⁻¹ : ℝ) = t ^ (-3 : ℝ) := by
      rw [Real.rpow_neg ht.1.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hexp, ←Real.rpow_mul ht.1.le]
    norm_num
  calc
    _ ≤ _ := h1
    _ ≤ ((t^3)⁻¹ * (∫ z in cube, (g z) ^ (5/3 : ℝ))) ^ (3/5 : ℝ) :=
      Real.rpow_le_rpow h3 h2 (by norm_num)
    _ = _ := by rw [Real.mul_rpow (inv_nonneg.mpr (pow_nonneg ht.1.le 3)) h4, hfactor]

end W589
