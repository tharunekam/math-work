import OMAStatements.S_wp_birch_and_swinnerton_dyer_conjecture
import BSDResearch.FiniteGaloisDescent

/-! The registered representative is the cocycle subtype defined by @carterleffen in the
canonical number-field BSD statement. The finite Galois extension here can depend on `c`.
The earlier accepted proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1` by
@carterleffen constructs a common splitting field for the special case of two-torsion-valued
representatives. -/

open WeierstrassCurve
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

/-- Each registered representative vanishes on the subgroup that fixes a finite Galois
extension. The subgroup is open and normal, with index the degree of the extension. -/
theorem registered_representative_splits (c : locallyTrivialCocycles E) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧ IsGalois K F ∧
      IsOpen (F.fixingSubgroup : Set (Field.absoluteGaloisGroup K)) ∧ F.fixingSubgroup.Normal ∧
      F.fixingSubgroup.FiniteIndex ∧ F.fixingSubgroup.index = Module.finrank K F ∧
      ∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup → c.val σ = 0 :=
  exists_finiteGalois_zero_restriction E c.val c.property.1 c.property.2.1

/-- The same extension also fixes every value of the representative, and the
representative is constant on each right translate by its fixing subgroup. -/
theorem registered_representative_finite_descent (c : locallyTrivialCocycles E) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧ IsGalois K F ∧
      (∀ τ : Field.absoluteGaloisGroup K, τ ∈ F.fixingSubgroup → c.val τ = 0) ∧
      ∀ (σ τ : Field.absoluteGaloisGroup K), τ ∈ F.fixingSubgroup →
        c.val (σ * τ) = c.val σ ∧ Affine.Point.map (W' := E) τ.toAlgHom (c.val σ) = c.val σ := by
  obtain ⟨F, hfin, hgal, _, hnormal, _, _, hzero⟩ := registered_representative_splits E c
  have hright (σ τ : Field.absoluteGaloisGroup K) (hτ : τ ∈ F.fixingSubgroup) :
      c.val (σ * τ) = c.val σ := by
    rw [c.property.2.1, hzero τ hτ, map_zero, add_zero]
  refine ⟨F, hfin, hgal, hzero, fun σ τ hτ => ⟨hright σ τ hτ, ?_⟩⟩
  calc
    Affine.Point.map (W' := E) τ.toAlgHom (c.val σ) = c.val (τ * σ) := by
      rw [c.property.2.1, hzero τ hτ, zero_add]
    _ = c.val (σ * (σ⁻¹ * τ * σ)) := by simp [← mul_assoc]
    _ = c.val σ := hright σ _ (hnormal.conj_mem' τ hτ σ)

end BSDResearch

#print axioms BSDResearch.exists_finiteGalois_zero_restriction
#print axioms BSDResearch.registered_representative_splits
#print axioms BSDResearch.registered_representative_finite_descent
