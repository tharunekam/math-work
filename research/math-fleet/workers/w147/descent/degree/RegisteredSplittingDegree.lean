import BSDResearch.RegisteredShaFactor
import BSDResearch.FiniteQuotientPeriod
import BSDResearch.RegisteredPeriod

/-! The period of a registered Tate–Shafarevich class divides the degree of every
finite Galois field on whose fixing subgroup a representative vanishes. -/

open scoped Classical
open WeierstrassCurve
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

/-- Finite Galois splitting degree is a multiple of the class period. -/
theorem shaPeriod_dvd_splitting_degree (c : locallyTrivialCocycles E)
    (F : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F] [IsGalois K F]
    (hzero : ∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup → c.val σ = 0) :
    shaPeriod E (Quot.mk _ c) ∣ Module.finrank K F := by
  change period (pointAction E) c.val ∣ Module.finrank K F
  rw [← IsGalois.card_aut_eq_finrank K F]
  obtain ⟨onto, d, hd⟩ := registered_factors_through_splitting_field E c F hzero
  exact period_dvd_card_of_finite_quotient
    (AlgEquiv.restrictNormalHom F : Field.absoluteGaloisGroup K →* Gal(F/K))
    onto (pointAction E) c.val c.property.2.1 d hd

/-- The representative whose values vanish can be any representative of the same class. -/
theorem shaPeriod_dvd_degree_of_equivalent_split (c d : locallyTrivialCocycles E)
    (heq : (Quot.mk _ c : sha E) = Quot.mk _ d)
    (F : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F] [IsGalois K F]
    (hzero : ∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup → d.val σ = 0) :
    shaPeriod E (Quot.mk _ c) ∣ Module.finrank K F := by
  rw [heq]
  exact shaPeriod_dvd_splitting_degree E d F hzero

/-- Every registered class has a finite Galois extension of degree divisible by its period;
the chosen representative vanishes on the fixing subgroup of that extension. -/
theorem shaPeriod_exists_splitting_degree (c : locallyTrivialCocycles E) :
    ∃ F : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      (∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup → c.val σ = 0) ∧
      shaPeriod E (Quot.mk _ c) ∣ Module.finrank K F := by
  obtain ⟨F, hfin, hgal, _, _, _, _, hzero⟩ := registered_representative_splits E c
  let := hfin
  let := hgal
  exact ⟨⟨F⟩, hzero, shaPeriod_dvd_splitting_degree E c F hzero⟩

end BSDResearch

#print axioms BSDResearch.shaPeriod_dvd_splitting_degree
#print axioms BSDResearch.shaPeriod_dvd_degree_of_equivalent_split
#print axioms BSDResearch.shaPeriod_exists_splitting_degree
