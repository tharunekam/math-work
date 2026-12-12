import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! Polynomial pullback regularity without currying. Staged; no native verdict. -/
namespace W863PolynomialFormPullback

open scoped ContDiff
variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Substitution in all slots is polynomial in the slot maps and linear in
the multilinear coefficient. The input tuple can vary independently. -/
theorem multilinear_pullback_on {j : ℕ} {r : ℕ∞ω} {U : Set D}
    (A : D → ContinuousMultilinearMap ℝ (fun _ : Fin j => F) G)
    (T : D → (Fin j → E →L[ℝ] F))
    (hA : ContDiffOn ℝ r A U) (hT : ContDiffOn ℝ r T U) :
    ContDiffOn ℝ r (fun x => (A x).compContinuousLinearMap (T x)) U := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin j => E) (fun _ : Fin j => F) G
  have hP : ContDiffOn ℝ r (fun x => P (T x)) U :=
    P.contDiff.comp_contDiffOn hT
  exact hP.clm_apply hA

/-- A continuous linear recovery of alternating coefficients from the
multilinear presentation suffices for full form-valued regularity.
The recovery is explicit input here, not an asserted Mathlib instance. -/
theorem alternating_pullback_on {j : ℕ} {r : ℕ∞ω} {U : Set D}
    (A : D → F [⋀^Fin j]→L[ℝ] G)
    (T : D → E →L[ℝ] F)
    (R : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) G →L[ℝ]
      (E [⋀^Fin j]→L[ℝ] G))
    (recover : ∀ a : E [⋀^Fin j]→L[ℝ] G, R a.toContinuousMultilinearMap = a)
    (hA : ContDiffOn ℝ r A U) (hT : ContDiffOn ℝ r T U) :
    ContDiffOn ℝ r (fun x => (A x).compContinuousLinearMap (T x)) U := by
  let L : (F [⋀^Fin j]→L[ℝ] G) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j => F) G :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have hL : ContDiffOn ℝ r (fun x => L (A x)) U :=
    L.contDiff.comp_contDiffOn hA
  have hT' : ContDiffOn ℝ r (fun x (_ : Fin j) => T x) U :=
    contDiffOn_pi.2 (fun _ => hT)
  have hP := multilinear_pullback_on (fun x => L (A x))
    (fun x (_ : Fin j) => T x) hL hT'
  have heq : (fun x => R ((L (A x)).compContinuousLinearMap (fun _ => T x))) =
      fun x => (A x).compContinuousLinearMap (T x) := by
    funext x
    change R (((A x).compContinuousLinearMap (T x)).toContinuousMultilinearMap) =
      (A x).compContinuousLinearMap (T x)
    exact recover _
  rw [← heq]
  exact R.contDiff.comp_contDiffOn hP

end W863PolynomialFormPullback
