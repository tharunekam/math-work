import W863CoordinateExterior
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Regularity of pulling back a C¹ ambient form by a C² parametrization.
Varying multilinear evaluation is proved for every finite arity, including
arity zero, by currying one slot at a time. -/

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
  induction j with
  | zero =>
    intro A v hA _
    let C := continuousMultilinearCurryFin0 ℝ F G
    have eq : (fun x => A x (fun i => v i x)) = fun x => C (A x) := by
      funext x
      change A x (fun i => v i x) = A x 0
      exact congrArg (fun w : Fin 0 → F => A x w) (Subsingleton.elim _ _)
    rw [eq]
    exact C.contDiff.comp hA
  | succ j ih =>
    intro A v hA hv
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => F) G
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin (j+1) => F) G →L[ℝ]
        (F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => F) G) :=
      C.toContinuousLinearEquiv.toContinuousLinearMap
    let B := fun x => L (A x) (v 0 x)
    have hcurry : ContDiff ℝ r (fun x => L (A x)) :=
      L.contDiff.comp hA
    have hB : ContDiff ℝ r B :=
      ContDiff.clm_apply (f := fun x => L (A x)) (g := v 0) hcurry (hv 0)
    have eq : (fun x => B x (fun i => v i.succ x)) = fun x => A x (fun i => v i x) := by
      funext x
      change A x (Fin.cons (v 0 x) (fun i : Fin j => v i.succ x)) = A x (fun i => v i x)
      exact congrArg (fun w : Fin (j+1) → F => A x w) (Fin.cons_self_tail (fun i => v i x))
    rw [← eq]
    exact ih B (fun i => v i.succ) hB (fun i => hv i.succ)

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
