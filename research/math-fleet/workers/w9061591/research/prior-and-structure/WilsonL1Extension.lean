import WilsonKernelGaussian
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
namespace W9061591.WilsonKernel
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter
open scoped InnerProductSpace

theorem test_mem_one {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    MemLp (fun x => t x) 1 volume :=
  (map_continuous t).memLp_of_hasCompactSupport (TestFunctionClass.map_hasCompactSupport t)

def testL1 (n : ℕ) : WilsonFamily.SeparatedTest n →ₗ[ℂ] Lp ℂ 1 (volume : Measure (Points n)) where
  toFun t := (test_mem_one t).toLp (fun x => t x)
  map_add' a b := by
    rw [← MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Eventually.of_forall fun _ => rfl)
  map_smul' c a := by
    rw [← MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Eventually.of_forall fun _ => rfl)

theorem testL1_injective (n : ℕ) : Function.Injective (testL1 n) := by
  intro a b e
  have hae := ((test_mem_one a).toLp_eq_toLp_iff (test_mem_one b)).mp e
  have h := Measure.eq_of_ae_eq hae (map_continuous a) (map_continuous b)
  ext x
  exact congrFun h x

theorem testL1_norm {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ‖testL1 n t‖ = ∫ x, ‖t x‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [(test_mem_one t).coeFn_toLp] with x hx
  exact congrArg norm hx

theorem extend_tests_to_L1 {n : ℕ} (L : WilsonFamily.SeparatedTest n →ₗ[ℂ] ℂ)
    (bound : ∀ t, ‖L t‖ ≤ ∫ x, ‖t x‖) :
    ∃ G : Lp ℂ 1 (volume : Measure (Points n)) →L[ℂ] ℂ,
      ‖G‖ ≤ 1 ∧ ∀ t, L t = G (testL1 n t) := by
  let J := testL1 n
  let e := LinearEquiv.ofInjective J (testL1_injective n)
  let f : J.range →ₗ[ℂ] ℂ := L.comp e.symm.toLinearMap
  have hb (x : J.range) : ‖f x‖ ≤ 1 * ‖x‖ := by
    have ids : J (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    change ‖L (e.symm x)‖ ≤ _
    calc
      _ ≤ ∫ a, ‖(e.symm x) a‖ := bound _
      _ = ‖J (e.symm x)‖ := (testL1_norm _).symm
      _ = 1 * ‖x‖ := by rw [ids, one_mul]; rfl
  let F := f.mkContinuous 1 hb
  obtain ⟨G, hG, hn⟩ := exists_extension_norm_eq J.range F
  refine ⟨G, hn.trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one hb), fun t => ?_⟩
  change L t = G (e t).val
  rw [hG (e t)]
  change L t = L (e.symm (e t))
  rw [e.symm_apply_apply]

def weightedL1 (n : ℕ) :
    Lp ℂ 2 (volume : Measure (Points n)) →L[ℂ] Lp ℂ 1 (volume : Measure (Points n)) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1 ((weight_mem n).toLp (@weight n))

theorem weightedL1_coe {n : ℕ} (q : Lp ℂ 2 (volume : Measure (Points n))) :
    ⇑(weightedL1 n q) =ᵐ[volume] fun x => weight x * q x := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) ((weight_mem n).toLp (@weight n)) q
  filter_upwards [h, (weight_mem n).coeFn_toLp] with x h1 h2
  change (weightedL1 n q) x = ((weight_mem n).toLp (@weight n)) x * q x at h1
  exact h1.trans (congrArg (fun z => z * q x) h2)

theorem weightedL1_embed {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    weightedL1 n (embed n t) = testL1 n t := by
  apply Lp.ext
  filter_upwards [weightedL1_coe (embed n t), (twisted_mem t).coeFn_toLp,
    (test_mem_one t).coeFn_toLp] with x h1 h2 h3
  change (embed n t) x = twisted t x at h2
  change (testL1 n t) x = t x at h3
  rw [h1,h2,h3]
  change weight x * (t x * unweight x) = t x
  rw [mul_left_comm,weight_inverse,mul_one]

theorem global_weighted_representer {n : ℕ} (L : WilsonFamily.SeparatedTest n →ₗ[ℂ] ℂ)
    (bound : ∀ t, ‖L t‖ ≤ ∫ x, ‖t x‖) :
    ∃ h : Lp ℂ 2 (volume : Measure (Points n)),
      (∀ t, L t = inner ℂ h (embed n t)) ∧
      ∀ q : Lp ℂ 2 (volume : Measure (Points n)),
        ‖inner ℂ h q‖ ≤ ∫ x, ‖weight x‖ * ‖q x‖ := by
  obtain ⟨G,hG,rep⟩ := extend_tests_to_L1 L bound
  let F := G.comp (weightedL1 n)
  let h := (InnerProductSpace.toDual ℂ _).symm F
  have eh (q) : inner ℂ h q = G (weightedL1 n q) := by
    rw [show h = (InnerProductSpace.toDual ℂ _).symm F from rfl,
      InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨h, fun t => ?_, fun q => ?_⟩
  · rw [eh,weightedL1_embed,rep]
  · rw [eh]
    calc
      _ ≤ ‖G‖ * ‖weightedL1 n q‖ := G.le_opNorm _
      _ ≤ 1 * ‖weightedL1 n q‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)
      _ = ∫ x, ‖weight x‖ * ‖q x‖ := by
        rw [one_mul,L1.norm_eq_integral_norm]
        apply integral_congr_ae
        filter_upwards [weightedL1_coe q] with x hx
        rw [hx,norm_mul]

end W9061591.WilsonKernel
end
