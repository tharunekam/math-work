import W863CoordinateExterior
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! Regularity of pulling back a C¹ ambient form by a C² parametrization.
Varying multilinear evaluation is proved for every finite arity, including
arity zero, via bundled polynomial substitution on scalar slot maps. -/

namespace W863PullbackRegularity

open OMA.S_wp_hodge_conjecture W863CoordinateExterior
open scoped ContDiff

/-- Applying a varying C^r multilinear map to C^r vectors preserves C^r. -/
theorem contDiff_multilinear_apply {D F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℕ∞ω} (j : ℕ) :
    ∀ (A : D → ContinuousMultilinearMap ℝ (fun _ : Fin j => F) G) (v : Fin j → D → F),
      ContDiff ℝ r A → (∀ i, ContDiff ℝ r (v i)) →
      ContDiff ℝ r (fun x => A x (fun i => v i x)) := by
  intro A v hA hv
  let T (x : D) (i : Fin j) : ℝ →L[ℝ] F :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (v i x)
  have hT : ContDiff ℝ r T := by
    apply contDiff_pi.2
    intro i
    exact contDiff_const.smulRight (hv i)
  let P := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin j => ℝ) (fun _ : Fin j => F) G
  have hP : ContDiff ℝ r (fun x => P (T x)) := P.contDiff.comp hT
  have hC : ContDiff ℝ r (fun x => (P (T x)) (A x)) := hP.clm_apply hA
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ) G (fun _ => 1)
  have hE : ContDiff ℝ r (fun x => ev (P (T x) (A x))) :=
    ev.contDiff.comp hC
  have eq : (fun x => ev (P (T x) (A x))) = fun x => A x (fun i => v i x) := by
    funext x
    change (A x) (fun i => (T x i) 1) = (A x) (fun i => v i x)
    apply congrArg (A x)
    funext i
    simp [T]
  rw [← eq]
  exact hE

/-- The same evaluation rule for forms, after the continuous linear forgetful map. -/
theorem contDiff_alternating_apply {D F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℕ∞ω} {j : ℕ}
    (A : D → F [⋀^Fin j]→L[ℝ] G) (v : Fin j → D → F)
    (hA : ContDiff ℝ r A) (hv : ∀ i, ContDiff ℝ r (v i)) :
    ContDiff ℝ r (fun x => A x (fun i => v i x)) := by
  let L : (F [⋀^Fin j]→L[ℝ] G) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => F) G :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  exact contDiff_multilinear_apply j (fun x => L (A x)) v (L.contDiff.comp hA) hv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

noncomputable def pullback (g : Param (j+1) → E) (form : AmbientForm E j) :
    AmbientForm (Param (j+1)) j :=
  fun x => (form (g x)).compContinuousLinearMap (fderiv ℝ g x)

theorem differentiable_pullback (g : Param (j+1) → E) (form : AmbientForm E j)
    (hω : ContDiff ℝ 1 form) (hg : ContDiff ℝ 2 g) : Differentiable ℝ (pullback g form) := by
  have hA : Differentiable ℝ (form ∘ g) :=
    (hω.differentiable one_ne_zero).comp (hg.differentiable (by norm_num))
  have hd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  intro x
  exact (hA x).continuousAlternatingMapCompContinuousLinearMap ((hd.differentiable one_ne_zero) x)

/-- Each coordinate coefficient of the pullback is C¹, as required in the
scalar fundamental theorem on an affine simplex. -/
theorem contDiff_coefficient_pullback (g : Param (j+1) → E) (form : AmbientForm E j)
    (hω : ContDiff ℝ 1 form) (hg : ContDiff ℝ 2 g) (i : Fin (j+1)) :
    ContDiff ℝ 1 (coefficient (pullback g form) i) := by
  have hA : ContDiff ℝ 1 (form ∘ g) := hω.comp (hg.of_le (by norm_num))
  have hd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  exact contDiff_alternating_apply (form ∘ g)
    (fun k x => fderiv ℝ g x (axis (i.succAbove k))) hA
    (fun _ => hd.clm_apply contDiff_const)

end W863PullbackRegularity
