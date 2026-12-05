import BSDResearch.RegisteredShaFactor
import Mathlib.FieldTheory.Galois.Infinite

/-! The finite quotient cocycle can take its values in the points over its splitting field.
The coordinate descent proof adapts the fixed-point argument of @carterleffen in the accepted
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1` (Apache-2.0) to an intermediate field of
one global algebraic closure. The fixed field identification is Mathlib's infinite Galois
correspondence. -/

open scoped Classical
open WeierstrassCurve
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

/-- A geometric point fixed by the fixing subgroup of `F` comes from an `F`-point. -/
theorem geometric_point_of_fixingSubgroup (F : IntermediateField K (AlgebraicClosure K))
    (P : Affine.Point (E⁄(AlgebraicClosure K)))
    (hf : ∀ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup →
      Affine.Point.map (W' := E) σ.toAlgHom P = P) :
    ∃ Q : Affine.Point (E⁄F), Affine.Point.map (W' := E) F.val Q = P := by
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    have hxy (σ : Gal(AlgebraicClosure K/K)) (hσ : σ ∈ F.fixingSubgroup) :
        σ x = x ∧ σ y = y := Affine.Point.some.inj (hf σ hσ)
    have hx : x ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
      exact fun σ hσ => (hxy σ hσ).1
    have hy : y ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
      exact fun σ hσ => (hxy σ hσ).2
    let u : F := ⟨x, hx⟩
    let v : F := ⟨y, hy⟩
    exact ⟨.some u v ((E.baseChange_nonsingular F.val.injective u v).mp h), rfl⟩

/-- For a suitable finite Galois F/K, every value of the cocycle is the image of an
F-rational point that depends only on the element of Gal(F/K). -/
theorem registered_factors_with_rational_values (c : locallyTrivialCocycles E) :
    ∃ F : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      ∃ z : Gal(F/K) → Affine.Point (E⁄F), ∀ σ : Field.absoluteGaloisGroup K,
        c.val σ = Affine.Point.map (W' := E) F.toIntermediateField.val
          (z (AlgEquiv.restrictNormalHom F σ)) := by
  obtain ⟨F, hfin, hgal, hzero, hfix⟩ := registered_representative_finite_descent E c
  let := hfin
  let := hgal
  obtain ⟨onto, d, hfac⟩ := registered_factors_through_splitting_field E c F hzero
  have hdesc (g : Gal(F/K)) :
      ∃ Q : Affine.Point (E⁄F), Affine.Point.map (W' := E) F.val Q = d g := by
    apply geometric_point_of_fixingSubgroup E F
    obtain ⟨σ, rfl⟩ := onto g
    rw [← hfac σ]
    exact fun τ hτ => (hfix σ τ hτ).2
  choose z hz using hdesc
  exact ⟨⟨F⟩, z, fun σ => (hfac σ).trans (hz _).symm⟩

end BSDResearch

#print axioms BSDResearch.geometric_point_of_fixingSubgroup
#print axioms BSDResearch.registered_factors_with_rational_values
