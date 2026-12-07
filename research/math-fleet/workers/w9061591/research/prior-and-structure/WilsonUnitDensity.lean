import WilsonL1Extension
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section
namespace W9061591.WilsonKernel
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter
open scoped InnerProductSpace

theorem pointwise_riesz_bound {n : ℕ} (h : Lp ℂ 2 (volume : Measure (Points n)))
    (bound : ∀ q : Lp ℂ 2 (volume : Measure (Points n)),
      ‖inner ℂ h q‖ ≤ ∫ x, ‖weight x‖ * ‖q x‖) :
    ∀ᵐ x ∂volume, ‖h x‖ ≤ ‖weight x‖ := by
  have sqInt := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
  have crossInt : Integrable (fun x => ‖weight x‖ * ‖h x‖) volume :=
    (weight_mem n).norm.integrable_mul (Lp.memLp h).norm
  have dom : (fun x => ‖h x‖ ^ 2) ≤ᵐ[volume] (fun x => ‖weight x‖ * ‖h x‖) := by
    apply ae_le_of_forall_setIntegral_le sqInt crossInt
    intro E hE _
    let cut := E.indicator (fun x => h x)
    have hc : MemLp cut 2 volume := (Lp.memLp h).indicator hE
    let q := hc.toLp cut
    have hq : ⇑q =ᵐ[volume] cut := hc.coeFn_toLp
    have i1 : inner ℂ h q = ((∫ x in E, ‖h x‖ ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def,←integral_complex_ofReal,←integral_indicator hE]
      apply integral_congr_ae
      filter_upwards [hq] with x hx
      rw [hx]
      by_cases he : x ∈ E
      · simp only [cut,Set.indicator_of_mem he, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      · simp [cut,he]
    have i2 : (∫ x, ‖weight x‖ * ‖q x‖) = ∫ x in E, ‖weight x‖ * ‖h x‖ := by
      rw [← integral_indicator hE]
      apply integral_congr_ae
      filter_upwards [hq] with x hx
      rw [hx]
      by_cases he : x ∈ E <;> simp [cut,he]
    have hb := bound q
    rw [i1,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun x => sq_nonneg ‖h x‖)),i2] at hb
    exact hb
  filter_upwards [dom] with x hx
  change ‖h x‖ ^ 2 ≤ ‖weight x‖ * ‖h x‖ at hx
  by_cases z : ‖h x‖ = 0
  · rw [z]
    exact norm_nonneg _
  · rw [pow_two] at hx
    have hp : 0 < ‖h x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
    exact le_of_not_gt (fun hgt => (not_lt_of_ge hx) (mul_lt_mul_of_pos_right hgt hp))

theorem represent_by_unit_density {n : ℕ} (L : WilsonFamily.SeparatedTest n →ₗ[ℂ] ℂ)
    (bound : ∀ t, ‖L t‖ ≤ ∫ x, ‖t x‖) :
    ∃ K : Points n → ℂ, AEStronglyMeasurable K volume ∧ (∀ x, ‖K x‖ ≤ 1) ∧
      ∀ t : WilsonFamily.SeparatedTest n,
        Integrable (fun x => t x * K x) ∧ L t = ∫ x, t x * K x := by
  obtain ⟨h,eq,global⟩ := global_weighted_representer L bound
  let k : Points n → ℂ := fun x => unweight x * star (h x)
  have hc : Continuous (@unweight n) := by unfold unweight; fun_prop
  have km : AEStronglyMeasurable k volume := hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h).star
  have kd : ∀ᵐ x ∂volume, ‖k x‖ ≤ 1 := by
    filter_upwards [pointwise_riesz_bound h global] with x hx
    change ‖unweight x * star (h x)‖ ≤ 1
    rw [norm_mul,norm_star]
    calc
      _ ≤ ‖unweight x‖ * ‖weight x‖ := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = 1 := by rw [←norm_mul,mul_comm,weight_inverse,norm_one]
  let K (x : Points n) := if ‖k x‖ ≤ 1 then k x else 0
  have aeq : k =ᵐ[volume] K := kd.mono (fun x hx => (if_pos hx).symm)
  refine ⟨K,km.congr aeq,fun x => ?_,fun t => ?_⟩
  · by_cases h : ‖k x‖ ≤ 1 <;> simp [K,h]
  · have vals : (fun x => inner ℂ (h x) ((embed n t) x)) =ᵐ[volume] fun x => t x * K x := by
      filter_upwards [(twisted_mem t).coeFn_toLp, aeq] with x hx he
      change (embed n t) x = twisted t x at hx
      rw [RCLike.inner_apply,hx,←he]
      exact mul_assoc _ _ _
    refine ⟨(L2.integrable_inner h (embed n t)).congr vals,?_⟩
    rw [eq,L2.inner_def]
    exact integral_congr_ae vals

end W9061591.WilsonKernel
end
