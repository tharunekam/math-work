import FiveCurveNormalDescent
import FiveLocalizedIdealDescent
import Mathlib.Algebra.Polynomial.Lifts

open Polynomial

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower Normalization

/-- Clearing one ordinate denominator gives an affine generator for a localized principal ideal. -/
theorem principal_localization_affine_generator
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (denominator : R) [IsLocalization.Away denominator S]
    (I : Ideal R) (principal : (I.map (algebraMap R S)).IsPrincipal) :
    ∃ generator : R,
      I.map (algebraMap R S) = Ideal.span {algebraMap R S generator} := by
  obtain ⟨generator, equal⟩ := principal
  obtain ⟨exponent, numerator, cleared⟩ :=
    IsLocalization.Away.surj denominator generator
  have unit : IsUnit ((algebraMap R S denominator) ^ exponent) :=
    (IsLocalization.Away.algebraMap_isUnit (S := S) denominator).pow exponent
  have same : Ideal.span ({algebraMap R S numerator} : Set S) =
      Ideal.span {generator} := by
    rw [← cleared]
    exact Ideal.span_singleton_mul_right_unit unit generator
  exact ⟨numerator, equal.trans same.symm⟩

/-- The nonzero coefficient values of a polynomial form a finite support. -/
def polynomialCoefficients {K : Type*} [Field K] (Q : K[X]) : Finset K := by
  classical
  exact Q.support.image Q.coeff

/-- Only the finitely many nonzero polynomial coefficients need preimages. -/
theorem polynomial_lift_from_coefficients
    {k K : Type*} [Field k] [Field K] (f : k →+* K) (Q : K[X])
    (captured : ∀ coefficient ∈ polynomialCoefficients Q,
      coefficient ∈ Set.range f) :
    ∃ P : k[X], P.map f = Q := by
  classical
  apply (Polynomial.mem_lifts (f := f) Q).mp
  apply (Polynomial.lifts_iff_coeff_lifts (f := f) Q).mpr
  intro index
  by_cases member : index ∈ Q.support
  · exact captured _ (Finset.mem_image.mpr ⟨index, member, rfl⟩)
  · have zero : Q.coeff index = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using member
    exact ⟨0, (map_zero f).trans zero.symm⟩

/-- The coefficient support of the actual two-polynomial quadratic numerator. -/
def quadraticCoefficients {K : Type*} [Field K] {Q : K[X]}
    (generator : doubleCover Q) : Finset K := by
  classical
  exact polynomialCoefficients generator.re ∪ polynomialCoefficients generator.im

/-- Capturing both coefficient sets gives an actual numerator over the smaller field. -/
theorem quadratic_lift_from_coefficients
    {k K : Type*} [Field k] [Field K] (f : k →+* K)
    (P : k[X]) (Q : K[X]) (compatible : P.map f = Q)
    (generator : doubleCover Q)
    (captured : ∀ coefficient ∈ quadraticCoefficients generator,
      coefficient ∈ Set.range f) :
    ∃ numerator : doubleCover P, doubleCoverMap f P Q compatible numerator = generator := by
  classical
  obtain ⟨real_part, real_equal⟩ := polynomial_lift_from_coefficients f generator.re
    (fun coefficient member => captured coefficient (Finset.mem_union_left _ member))
  obtain ⟨imaginary_part, imaginary_equal⟩ :=
    polynomial_lift_from_coefficients f generator.im
      (fun coefficient member => captured coefficient (Finset.mem_union_right _ member))
  exact ⟨⟨real_part, imaginary_part⟩, QuadraticAlgebra.ext real_equal imaginary_equal⟩

/-- The existing coordinate-ring projection is normalized on the whole quadratic algebra. -/
theorem curve_projection_one
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (P : k[X]) (functional : K →ₗ[k] k) (one : functional 1 = 1) :
    letI : Algebra (doubleCover P) (doubleCover (P.map (algebraMap k K))) :=
      (doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl).toAlgebra
    curveProjection P functional 1 = 1 := by
  let : Algebra (doubleCover P) (doubleCover (P.map (algebraMap k K))) :=
    (doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl).toAlgebra
  apply QuadraticAlgebra.ext
  · change polynomialProjection functional 1 = 1
    simpa using polynomialProjection_map functional one (1 : k[X])
  · change polynomialProjection functional 0 = 0
    exact map_zero _

/-- Principality on the geometric ordinate open descends once the numerator's coefficients descend. -/
theorem curve_localized_principal_descent
    {k K Aopen Bopen : Type*} [Field k] [Field K] [Algebra k K]
    [CommRing Aopen] [CommRing Bopen]
    (P : k[X]) (Q : K[X]) (compatible : P.map (algebraMap k K) = Q)
    [Algebra (doubleCover P) Aopen] [Algebra (doubleCover Q) Bopen]
    [IsLocalization.Away (ycoord P) Aopen] [IsLocalization.Away (ycoord Q) Bopen]
    (I : Ideal (doubleCover P)) (generator : doubleCover Q)
    (principal :
      (I.map (doubleCoverMap (algebraMap k K) P Q compatible)).map
        (algebraMap (doubleCover Q) Bopen) =
        Ideal.span {algebraMap (doubleCover Q) Bopen generator})
    (captured : ∀ coefficient ∈ quadraticCoefficients generator,
      coefficient ∈ Set.range (algebraMap k K)) :
    (I.map (algebraMap (doubleCover P) Aopen)).IsPrincipal := by
  classical
  subst Q
  let : Algebra (doubleCover P) (doubleCover (P.map (algebraMap k K))) :=
    (doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl).toAlgebra
  have mapped_ordinate :
      algebraMap (doubleCover P) (doubleCover (P.map (algebraMap k K))) (ycoord P) =
        ycoord (P.map (algebraMap k K)) := by
    change doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl (ycoord P) = _
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, ycoord]
  have : IsLocalization.Away
      (algebraMap (doubleCover P) (doubleCover (P.map (algebraMap k K))) (ycoord P))
      Bopen := by
    rw [mapped_ordinate]
    infer_instance
  obtain ⟨functional, normalized⟩ :=
    Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  obtain ⟨numerator, equal⟩ := quadratic_lift_from_coefficients (algebraMap k K)
    P (P.map (algebraMap k K)) rfl generator captured
  have principal_mapped := principal
  rw [← equal] at principal_mapped
  have descended := localized_ideal_equality_of_descended_generator
    (Aopen := Aopen) (Bopen := Bopen) (ycoord P)
    (curveProjection P functional) (curve_projection_one P functional normalized)
    I numerator principal_mapped
  exact ⟨algebraMap (doubleCover P) Aopen numerator, descended⟩

/-- A geometric principal ideal has one finite coefficient support that suffices
for principality over every intermediate coefficient field containing that support. -/
theorem finite_support_for_localized_principality
    {K Bopen : Type*} [Field K] [CommRing Bopen]
    (Q : K[X]) [Algebra (doubleCover Q) Bopen]
    [IsLocalization.Away (ycoord Q) Bopen]
    (J : Ideal (doubleCover Q))
    (principal : (J.map (algebraMap (doubleCover Q) Bopen)).IsPrincipal) :
    ∃ coefficients : Finset K,
      ∀ (k : Type*) [Field k] (f : k →+* K) (P : k[X])
        (compatible : P.map f = Q) (I : Ideal (doubleCover P))
        (Aopen : Type*) [CommRing Aopen] [Algebra (doubleCover P) Aopen]
        [IsLocalization.Away (ycoord P) Aopen],
        I.map (doubleCoverMap f P Q compatible) = J →
        (∀ coefficient ∈ coefficients, coefficient ∈ Set.range f) →
        (I.map (algebraMap (doubleCover P) Aopen)).IsPrincipal := by
  obtain ⟨generator, equal⟩ :=
    principal_localization_affine_generator (ycoord Q) J principal
  refine ⟨quadraticCoefficients generator, ?_⟩
  intro k field_k f P compatible I Aopen ring_open curve_algebra localization matching captured
  let : Algebra k K := f.toAlgebra
  exact curve_localized_principal_descent (Aopen := Aopen) (Bopen := Bopen)
    P Q compatible I generator (by rw [matching]; exact equal) captured

#print axioms principal_localization_affine_generator
#print axioms polynomial_lift_from_coefficients
#print axioms quadratic_lift_from_coefficients
#print axioms curve_projection_one
#print axioms curve_localized_principal_descent
#print axioms finite_support_for_localized_principality

end
end BealCM.FiveFibre.GeometricOdd
