import WilsonKernelRiesz
import WilsonFamilyConstruction
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

noncomputable section
namespace W9061591.WilsonKernel
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter
open scoped InnerProductSpace

def weight {n : ℕ} (x : Points n) : ℂ := (Real.exp (-‖x‖^2) : ℝ)
def unweight {n : ℕ} (x : Points n) : ℂ := (Real.exp (‖x‖^2) : ℝ)

theorem weight_inverse {n : ℕ} (x : Points n) : weight x * unweight x = 1 := by
  simp only [weight,unweight,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]

theorem weight_mem (n : ℕ) : MemLp (@weight n) 2 volume := by
  have hc : Continuous (@weight n) := by unfold weight; fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have eq : (fun x : Points n => ‖weight x‖^2) = fun x => Real.exp (-(2:ℝ)*‖x‖^2) := by
    funext x
    rw [weight,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),pow_two,← Real.exp_add]
    congr 1
    ring
  rw [eq]
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0:ℝ)<2)]
  positivity

def twisted {n : ℕ} (t : WilsonFamily.SeparatedTest n) (x : Points n) : ℂ := t x*unweight x

theorem twisted_cont {n : ℕ} (t : WilsonFamily.SeparatedTest n) : Continuous (twisted t) := by
  exact (map_continuous t).mul (by unfold unweight; fun_prop)

theorem twisted_mem {n : ℕ} (t : WilsonFamily.SeparatedTest n) : MemLp (twisted t) 2 volume :=
  (twisted_cont t).memLp_of_hasCompactSupport (TestFunctionClass.map_hasCompactSupport t).mul_right

def embed (n : ℕ) : WilsonFamily.SeparatedTest n →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Points n)) where
  toFun t := (twisted_mem t).toLp (twisted t)
  map_add' a b := by
    rw [← MemLp.toLp_add]
    apply (MemLp.toLp_eq_toLp_iff _ _).mpr
    exact Eventually.of_forall fun x => add_mul _ _ _
  map_smul' c a := by
    rw [← MemLp.toLp_const_smul]
    apply (MemLp.toLp_eq_toLp_iff _ _).mpr
    exact Eventually.of_forall fun x => mul_assoc _ _ _

theorem embed_injective (n : ℕ) : Function.Injective (embed n) := by
  intro a b e
  have hae := ((twisted_mem a).toLp_eq_toLp_iff (twisted_mem b)).mp e
  have e' := Measure.eq_of_ae_eq hae (twisted_cont a) (twisted_cont b)
  ext x
  have nz : unweight x ≠ 0 := by unfold unweight; exact_mod_cast (Real.exp_pos _).ne'
  exact mul_right_cancel₀ nz (congrFun e' x)

theorem L1_le_twisted {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    (∫ x, ‖t x‖) ≤ ‖(weight_mem n).toLp (@weight n)‖*‖embed n t‖ := by
  have h (x : Points n) : ‖t x‖ = ‖weight x‖*‖twisted t x‖ := by
    rw [← norm_mul]
    change ‖t x‖ = ‖weight x*(t x*unweight x)‖
    rw [mul_left_comm,weight_inverse,mul_one]
  change (∫ x, ‖t x‖) ≤ ‖(weight_mem n).toLp (@weight n)‖ * ‖(twisted_mem t).toLp (twisted t)‖
  simpa only [← h] using L2_product_estimate (weight_mem n) (twisted_mem t)

theorem represent_by_density {n : ℕ} (L : WilsonFamily.SeparatedTest n →ₗ[ℂ] ℂ)
    (bound : ∀ t, ‖L t‖ ≤ ∫ x, ‖t x‖) :
    ∃ K : Points n → ℂ, AEStronglyMeasurable K volume ∧
      ∀ t : WilsonFamily.SeparatedTest n,
        Integrable (fun x => t x*K x) ∧ L t = ∫ x, t x*K x := by
  obtain ⟨h,eq⟩ := riesz_on_test_image (embed n) (embed_injective n) L
    ‖(weight_mem n).toLp (@weight n)‖ (fun t => (bound t).trans (L1_le_twisted t))
  let K : Points n → ℂ := fun x => unweight x * star (h x)
  have cont : Continuous (@unweight n) := by unfold unweight; fun_prop
  refine ⟨K,cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h).star,?_⟩
  intro t
  have vals : (fun x => inner ℂ (h x) ((embed n t) x)) =ᵐ[volume] fun x => t x*K x := by
    filter_upwards [(twisted_mem t).coeFn_toLp] with x hx
    change (embed n t) x = twisted t x at hx
    rw [RCLike.inner_apply,hx]
    exact mul_assoc _ _ _
  refine ⟨(L2.integrable_inner h (embed n t)).congr vals,?_⟩
  rw [eq,L2.inner_def]
  exact integral_congr_ae vals

end W9061591.WilsonKernel
end
