import FiveCurvePrincipalSupport

open Polynomial
namespace BealCM.FiveFibre.Normalization
noncomputable section

/-- A descended affine generator generates the original ideal when
coefficient extension has a normalized linear retraction. -/
theorem affine_ideal_equality_of_descended_generator {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B]
    (projection : B →ₗ[A] A) (one : projection 1 = 1)
    (I : Ideal A) (generator : A)
    (principal :
      I.map (algebraMap A B) = Ideal.span {algebraMap A B generator}) :
    I = Ideal.span {generator} := by
  have same : I.map (algebraMap A B) =
      (Ideal.span ({generator} : Set A)).map (algebraMap A B) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact principal
  apply le_antisymm
  · intro a member
    apply ideal_mem_of_map_mem projection one (Ideal.span {generator}) a
    rw [← same]
    exact Ideal.mem_map_of_mem (algebraMap A B) member
  · intro a member
    apply ideal_mem_of_map_mem projection one I a
    rw [same]
    exact Ideal.mem_map_of_mem (algebraMap A B) member

end
end BealCM.FiveFibre.Normalization

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower Normalization

/-- Full affine principality descends when the actual quadratic
generator's finite coefficient support descends. -/
theorem curve_affine_principal_descent {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (P : k[X]) (Q : K[X]) (compatible : P.map (algebraMap k K) = Q)
    (I : Ideal (doubleCover P)) (generator : doubleCover Q)
    (principal :
      I.map (doubleCoverMap (algebraMap k K) P Q compatible) = Ideal.span {generator})
    (captured : ∀ coefficient ∈ quadraticCoefficients generator,
      coefficient ∈ Set.range (algebraMap k K)) :
    I.IsPrincipal := by
  subst Q
  let : Algebra (doubleCover P) (doubleCover (P.map (algebraMap k K))) :=
    (doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl).toAlgebra
  obtain ⟨functional, normalized⟩ :=
    Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  obtain ⟨numerator, equal⟩ := quadratic_lift_from_coefficients (algebraMap k K)
    P (P.map (algebraMap k K)) rfl generator captured
  have mapped :
      I.map (algebraMap (doubleCover P) (doubleCover (P.map (algebraMap k K)))) =
        Ideal.span {algebraMap (doubleCover P)
          (doubleCover (P.map (algebraMap k K))) numerator} := by
    change I.map (doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl) =
      Ideal.span {doubleCoverMap (algebraMap k K) P (P.map (algebraMap k K)) rfl numerator}
    rw [equal]
    exact principal
  exact ⟨numerator, affine_ideal_equality_of_descended_generator
    (curveProjection P functional) (curve_projection_one P functional normalized)
    I numerator mapped⟩

/-- One finite coefficient support suffices to descend an actual
affine principal ideal through every compatible coefficient field. -/
theorem finite_support_for_affine_principality {K : Type*} [Field K]
    (Q : K[X]) (J : Ideal (doubleCover Q)) (principal : J.IsPrincipal) :
    ∃ coefficients : Finset K,
      ∀ (k : Type*) [Field k] (f : k →+* K) (P : k[X])
        (compatible : P.map f = Q) (I : Ideal (doubleCover P)),
        I.map (doubleCoverMap f P Q compatible) = J →
        (∀ coefficient ∈ coefficients, coefficient ∈ Set.range f) →
        I.IsPrincipal := by
  obtain ⟨generator, equality⟩ := principal
  refine ⟨quadraticCoefficients generator, ?_⟩
  intro k field_k f P compatible I matching captured
  let : Algebra k K := f.toAlgebra
  exact curve_affine_principal_descent P Q compatible I generator
    (matching.trans equality) captured

#print axioms Normalization.affine_ideal_equality_of_descended_generator
#print axioms curve_affine_principal_descent
#print axioms finite_support_for_affine_principality

end
end BealCM.FiveFibre.GeometricOdd
