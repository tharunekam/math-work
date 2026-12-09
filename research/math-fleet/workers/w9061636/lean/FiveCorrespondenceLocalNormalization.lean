import FiveCorrespondenceLocalMinpoly
import FiveCorrespondenceSplitFibre
import FiveSplitFibreProduct

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd BealCM.RealCorrespondence
noncomputable section

/-- The actual generic Frey correspondence and its two simple
specialized branches produce the two normalization evaluations and the
complete source-fibre ideal product, with no multiplicity left implicit. -/
theorem correspondence_local_normalization
    {R K k : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [CharZero K] [Field k]
    (P : K[X]) [IsDomain (doubleCover P)] (A r : K)
    [Algebra R (FractionRing (doubleCover P))]
    [IsFractionRing R (FractionRing (doubleCover P))]
    [Fact (Irreducible (functionCorrespondencePolynomial P A r))]
    (a root s v : R) (leading : Rˣ)
    (leading_value : (leading : R) = 4 * s ^ 2)
    (image_a : algebraMap R (FractionRing (doubleCover P)) a =
      algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P A))
    (image_root : algebraMap R (FractionRing (doubleCover P)) root =
      algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P r))
    (image_s : algebraMap R (FractionRing (doubleCover P)) s =
      algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P))
    (image_v : algebraMap R (FractionRing (doubleCover P)) v =
      algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P))
    (red : R →+* k) [IsLocalHom red] (surjective : Function.Surjective red)
    (z₀ z₁ : k) (distinct : z₀ ≠ z₁)
    (first : correspondence (red a) (red root) (red s) (red v) z₀ = 0)
    (second : correspondence (red a) (red root) (red s) (red v) z₁ = 0) :
    let F := FractionRing (doubleCover P)
    let q := functionCorrespondencePolynomial P A r
    let L := AdjoinRoot q
    let basis := AdjoinRoot.powerBasis (Fact.out : Irreducible q).ne_zero
    ∃ integral : IsIntegral R (AdjoinRoot.root q),
      ∃ d : Rˣ, Algebra.discr F basis.basis = algebraMap R F (d : R) ∧
      ∃ e₀ e₁ : integralClosure R L →+* k,
        Function.Surjective e₀ ∧ Function.Surjective e₁ ∧
        (∀ t, e₀ (algebraMap R (integralClosure R L) t) = red t) ∧
        (∀ t, e₁ (algebraMap R (integralClosure R L) t) = red t) ∧
        e₀ (⟨AdjoinRoot.root q, integral⟩ : integralClosure R L) = z₀ ∧
        e₁ (⟨AdjoinRoot.root q, integral⟩ : integralClosure R L) = z₁ ∧
        RingHom.ker e₀ ≠ RingHom.ker e₁ ∧
        (RingHom.ker red).map (algebraMap R (integralClosure R L)) =
          RingHom.ker e₀ * RingHom.ker e₁ := by
  let F := FractionRing (doubleCover P)
  let q := functionCorrespondencePolynomial P A r
  let L := AdjoinRoot q
  let basis := AdjoinRoot.powerBasis (Fact.out : Irreducible q).ne_zero
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F L := inferInstance
  let b := (↑leading⁻¹ : R) *
    (-(root + 1) * v + (root - 3) * s ^ 3 + (root + 5) * a)
  let c := (↑leading⁻¹ : R) *
    ((root - 1) * s * v + (root - 1) * s ^ 4 + (3 * root + 5) * a * s)
  obtain ⟨integral, minimal, dimension⟩ :=
    correspondence_local_minpoly P A r a root s v leading leading_value
      image_a image_root image_s image_v
  obtain ⟨_, _, split, unit⟩ :=
    correspondence_split_fibre red a root s v leading leading_value
      z₀ z₁ distinct first second
  obtain ⟨d, value⟩ := unit
  have minimal_fraction :
      minpoly F basis.gen =
        X ^ 2 + C (algebraMap R F b) * X + C (algebraMap R F c) := by
    change minpoly F (AdjoinRoot.root q) = _
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' F integral, minimal]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  have discriminant : Algebra.discr F basis.basis = algebraMap R F (d : R) := by
    rw [quadratic_power_basis_discriminant basis dimension _ _ minimal_fraction, value]
    simp only [_root_.map_sub, _root_.map_pow, _root_.map_mul, _root_.map_ofNat]
  have split_minimal :
      (minpoly R basis.gen).map red = (X - C z₀) * (X - C z₁) := by
    change (minpoly R (AdjoinRoot.root q)).map red = _
    rw [minimal]
    exact split
  have root₀ : (minpoly R basis.gen).eval₂ red z₀ = 0 := by
    rw [← eval_map, split_minimal]
    simp
  have root₁ : (minpoly R basis.gen).eval₂ red z₁ = 0 := by
    rw [← eval_map, split_minimal]
    simp
  let e₀ := normalizationFibreEvaluation basis integral d discriminant red z₀ root₀
  let e₁ := normalizationFibreEvaluation basis integral d discriminant red z₁ root₁
  refine ⟨integral, d, discriminant, e₀, e₁,
    normalization_fibre_evaluation_surjective basis integral d discriminant red surjective z₀ root₀,
    normalization_fibre_evaluation_surjective basis integral d discriminant red surjective z₁ root₁,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact normalization_fibre_evaluation_algebraMap basis integral d discriminant red z₀ root₀
  · exact normalization_fibre_evaluation_algebraMap basis integral d discriminant red z₁ root₁
  · exact normalization_fibre_evaluation_generator basis integral d discriminant red z₀ root₀
  · exact normalization_fibre_evaluation_generator basis integral d discriminant red z₁ root₁
  · exact normalization_fibre_kernels_ne basis integral d discriminant red surjective
      z₀ z₁ root₀ root₁ distinct
  · exact normalization_split_fibre_product basis integral d discriminant red surjective
      z₀ z₁ distinct split_minimal root₀ root₁

#print axioms correspondence_local_normalization

end
end BealCM.FiveFibre.ProjectiveCorrespondence
