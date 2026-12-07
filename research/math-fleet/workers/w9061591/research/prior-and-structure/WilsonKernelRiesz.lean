import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib

namespace W9061591.WilsonKernel
open MeasureTheory
open scoped InnerProductSpace

theorem riesz_on_test_image {T H : Type*} [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : T →ₗ[ℂ] H) (injective : Function.Injective J) (L : T →ₗ[ℂ] ℂ) (B : ℝ)
    (bound : ∀ t, ‖L t‖ ≤ B*‖J t‖) :
    ∃ h : H, ∀ t, L t = inner ℂ h (J t) := by
  let e := LinearEquiv.ofInjective J injective
  let f : J.range →ₗ[ℂ] ℂ := L.comp e.symm.toLinearMap
  have hb (x : J.range) : ‖f x‖ ≤ B*‖x‖ := by
    have ids : J (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    change ‖L (e.symm x)‖ ≤ _
    simpa only [ids, Submodule.norm_coe] using bound (e.symm x)
  let F := f.mkContinuous B hb
  obtain ⟨G,hG,_⟩ := exists_extension_norm_eq J.range F
  refine ⟨(InnerProductSpace.toDual ℂ H).symm G,fun t => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  change L t = G (e t).val
  rw [hG (e t)]
  change L t = L (e.symm (e t))
  rw [e.symm_apply_apply]

theorem L2_product_estimate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, ‖a x‖*‖b x‖ ∂μ) ≤ ‖ha.toLp a‖*‖hb.toLp b‖ := by
  let A := ha.norm.toLp (fun x => ‖a x‖)
  let B := hb.norm.toLp (fun x => ‖b x‖)
  have ea : ‖A‖ = ‖ha.toLp a‖ := by simp only [A,Lp.norm_toLp,eLpNorm_norm]
  have eb : ‖B‖ = ‖hb.toLp b‖ := by simp only [B,Lp.norm_toLp,eLpNorm_norm]
  have eq : (∫ x, ‖a x‖*‖b x‖ ∂μ) = inner ℝ A B := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.norm.coeFn_toLp,hb.norm.coeFn_toLp] with x hx hy
    change ‖a x‖*‖b x‖ = inner ℝ (A x) (B x)
    rw [show A x = ‖a x‖ from hx,show B x = ‖b x‖ from hy,Real.inner_apply]
  rw [eq,← ea,← eb]
  exact real_inner_le_norm _ _

end W9061591.WilsonKernel
