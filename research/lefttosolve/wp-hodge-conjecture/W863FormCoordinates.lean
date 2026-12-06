import W863PullbackRegularity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A varying alternating form on a finite-dimensional real domain is smooth if
its values on every tuple of basis vectors are smooth. The finite tuple-evaluation
map has a continuous linear left inverse; applying it retains the topology of the
space of forms instead of asserting only pointwise coordinate regularity. -/
namespace W863FormCoordinates

open OMA.S_wp_hodge_conjecture
open scoped ContDiff

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def evaluations (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) :
    (E [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin j → Fin (Module.finrank ℝ E)) → ℂ) where
  toFun A v := A (fun i => Module.finBasis ℝ E (v i))
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem evaluations_injective (j : ℕ) : Function.Injective (evaluations E j) := by
  intro A B same
  have eqn : A.toMultilinearMap = B.toMultilinearMap :=
    Module.Basis.ext_multilinear (fun _ : Fin j => Module.finBasis ℝ E)
      (fun v => congrFun same v)
  exact DFunLike.ext _ _ fun v => DFunLike.congr_fun eqn v

theorem contDiff_of_coordinates {j : ℕ} {r : ℕ∞ω} (A : D → E [⋀^Fin j]→L[ℝ] ℂ)
    (hc : ∀ v : Fin j → Fin (Module.finrank ℝ E),
      ContDiff ℝ r (fun x => A x (fun i => Module.finBasis ℝ E (v i)))) :
    ContDiff ℝ r A := by
  let L := evaluations E j
  let R : ((Fin j → Fin (Module.finrank ℝ E)) → ℂ) →L[ℝ] (E [⋀^Fin j]→L[ℝ] ℂ) :=
    ⟨L.leftInverse,L.leftInverse.continuous_of_finiteDimensional⟩
  have hk : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr (evaluations_injective j)
  have same : (fun x => R (L (A x))) = A :=
    funext fun x => LinearMap.leftInverse_apply_of_inj hk (A x)
  have smooth : ContDiff ℝ r (fun x => L (A x)) := contDiff_pi.mpr hc
  rw [← same]
  exact R.contDiff.comp smooth

noncomputable def pull (S : E → F) {j : ℕ} (form : AmbientForm F j) : AmbientForm E j :=
  fun x => (form (S x)).compContinuousLinearMap (fderiv ℝ S x)

theorem contDiff_pull {j : ℕ} {r : ℕ∞ω} (S : E → F) (form : AmbientForm F j)
    (hω : ContDiff ℝ r form) (hS : ContDiff ℝ r S) (hdS : ContDiff ℝ r (fderiv ℝ S)) :
    ContDiff ℝ r (pull S form) := by
  apply contDiff_of_coordinates
  intro v
  exact W863PullbackRegularity.contDiff_alternating_apply (form ∘ S)
    (fun i x => fderiv ℝ S x (Module.finBasis ℝ E (v i))) (hω.comp hS)
    (fun _ => hdS.clm_apply contDiff_const)

end W863FormCoordinates
