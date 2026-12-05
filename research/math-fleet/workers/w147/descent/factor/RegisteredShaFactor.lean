import BSDResearch.RegisteredShaDescent
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! The registered affine-point cocycle descends along the restriction to every normal
splitting subextension. For the finite Galois extension supplied by the Krull topology,
this gives an explicit factorization through a finite Galois group. -/

open scoped Classical
open WeierstrassCurve
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

theorem registered_factors_through_splitting_field (c : locallyTrivialCocycles E)
    (F : IntermediateField K (AlgebraicClosure K)) [Normal K F]
    (hzero : ∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup → c.val σ = 0) :
    Function.Surjective (AlgEquiv.restrictNormalHom F : Field.absoluteGaloisGroup K →* Gal(F/K)) ∧
      ∃ d : Gal(F/K) → Affine.Point (E⁄(AlgebraicClosure K)),
        ∀ σ : Field.absoluteGaloisGroup K, c.val σ = d ((AlgEquiv.restrictNormalHom F : Field.absoluteGaloisGroup K →* Gal(F/K)) σ) := by
  let π : Field.absoluteGaloisGroup K →* Gal(F/K) := AlgEquiv.restrictNormalHom F
  have onto : Function.Surjective π :=
    AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) (E := AlgebraicClosure K)
  let lift : Gal(F/K) → Field.absoluteGaloisGroup K := Function.surjInv onto
  refine ⟨onto, fun x => c.val (lift x), fun σ => ?_⟩
  let τ : Field.absoluteGaloisGroup K := lift (π σ)
  change c.val σ = c.val τ
  have hπ : π τ = π σ := Function.rightInverse_surjInv onto (π σ)
  have hfix : σ⁻¹ * τ ∈ F.fixingSubgroup := by
    rw [← F.restrictNormalHom_ker]
    change π (σ⁻¹ * τ) = 1
    rw [map_mul, map_inv, hπ, inv_mul_cancel]
  have h := c.property.2.1 σ (σ⁻¹ * τ)
  rw [hzero _ hfix, map_zero, add_zero] at h
  have hmul : σ * (σ⁻¹ * τ) = τ := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  rw [hmul] at h
  exact h.symm

/-- There is a finite Galois group onto which the absolute Galois group maps and
through which the registered representative factors as a function. -/
theorem registered_factors_through_finite_galois (c : locallyTrivialCocycles E) :
    ∃ F : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      Function.Surjective (AlgEquiv.restrictNormalHom F : Field.absoluteGaloisGroup K →* Gal(F/K)) ∧
      ∃ d : Gal(F/K) → Affine.Point (E⁄(AlgebraicClosure K)),
        ∀ σ : Field.absoluteGaloisGroup K, c.val σ = d ((AlgEquiv.restrictNormalHom F : Field.absoluteGaloisGroup K →* Gal(F/K)) σ) := by
  obtain ⟨F, hfin, hgal, _, _, _, _, hzero⟩ := registered_representative_splits E c
  let := hfin
  let := hgal
  exact ⟨⟨F⟩, registered_factors_through_splitting_field E c F hzero⟩

end BSDResearch

#print axioms BSDResearch.registered_factors_through_splitting_field
#print axioms BSDResearch.registered_factors_through_finite_galois
