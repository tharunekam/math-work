import W863PolynomialFormPullback
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.Projective

/-! Staged finite-dimensional recovery of alternating coefficients.
No native verdict. This discharges the explicit recovery input of
W863PolynomialFormPullback for finite-dimensional real domain and values. -/
namespace W863FiniteFormRecovery

open scoped ContDiff

variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The normed space of continuous multilinear maps is finite dimensional:
forgetting continuity injects it into the algebraic multilinear space. -/
theorem finite_multilinear (j : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j => E) G) := by
  let Q : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) G →ₗ[ℝ]
      MultilinearMap ℝ (fun _ : Fin j => E) G :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  exact FiniteDimensional.of_injective Q ContinuousMultilinearMap.toMultilinearMap_injective

/-- A linear retraction of the alternating inclusion is continuous because
its domain is finite dimensional. No operator-norm antisymmetrization proof
or completeness hypothesis on a variable chart is needed. -/
theorem exists_recovery (j : ℕ) :
    ∃ R : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) G →L[ℝ]
        (E [⋀^Fin j]→L[ℝ] G),
      ∀ a : E [⋀^Fin j]→L[ℝ] G, R a.toContinuousMultilinearMap = a := by
  letI : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j => E) G) :=
    finite_multilinear (E := E) (G := G) j
  let L : (E [⋀^Fin j]→L[ℝ] G) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j => E) G :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have hi : Function.Injective L.toLinearMap :=
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  have hk : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hi
  let R : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) G →L[ℝ]
      (E [⋀^Fin j]→L[ℝ] G) := L.toLinearMap.leftInverse.toContinuousLinearMap
  refine ⟨R, ?_⟩
  intro a
  change L.toLinearMap.leftInverse (L.toLinearMap a) = a
  exact LinearMap.leftInverse_apply_of_inj hk a

/-- Actual alternating pullback regularity on an arbitrary parameter set,
without a caller-supplied recovery operator. -/
theorem alternating_pullback_on_finite {j : ℕ} {r : ℕ∞ω} {U : Set D}
    (A : D → F [⋀^Fin j]→L[ℝ] G)
    (T : D → E →L[ℝ] F)
    (hA : ContDiffOn ℝ r A U) (hT : ContDiffOn ℝ r T U) :
    ContDiffOn ℝ r (fun x => (A x).compContinuousLinearMap (T x)) U := by
  obtain ⟨R, hR⟩ := exists_recovery (E := E) (G := G) j
  exact W863PolynomialFormPullback.alternating_pullback_on A T R hR hA hT

end W863FiniteFormRecovery
