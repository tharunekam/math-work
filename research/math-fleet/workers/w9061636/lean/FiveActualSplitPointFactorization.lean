import FiveSplitPointFactorization
import FiveNormalizationEvaluationPrimes

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

/-- The actual split local evaluation kernels determine the complete
point pullback in the actual target normalization. Finite second
projection values derive the nonzero global primes and their exact
contractions required by the full multiplicity calculation. -/
theorem actual_normalization_split_point_factorization
    {k A L : Type*} [Field k] [CommRing A] [Field L] [Algebra A L]
    (P Q : k[X]) [Algebra (doubleCover Q) L]
    [IsDedekindDomain (integralClosure (doubleCover Q) L)]
    [IsFractionRing (integralClosure (doubleCover Q) L) L]
    [IsDedekindDomain (integralClosure A L)]
    [IsFractionRing (integralClosure A L) L]
    (degree : P.natDegree = 5)
    (u v : k) (point : v ^ 2 = P.eval u)
    [(pointIdeal P u v).IsPrime]
    [Algebra (doubleCover P) A]
    [IsLocalization (pointIdeal P u v).primeCompl A]
    (coefficientMap : k →+* integralClosure (doubleCover Q) L)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ c : k,
      j (scalar P c) =
        algebraMap (integralClosure (doubleCover Q) L) L (coefficientMap c))
    (compatible : (algebraMap A L).comp (algebraMap (doubleCover P) A) = j)
    (source : doubleCover P →+* integralClosure A L)
    (source_coordinates : ∀ a, algebraMap (integralClosure A L) L (source a) = j a)
    (second_injective : Function.Injective (algebraMap (doubleCover Q) L))
    (target : doubleCover Q →+* integralClosure A L)
    (target_compatible : (integralClosure A L).val.toRingHom.comp target =
      algebraMap (doubleCover Q) L)
    (e₀ e₁ : integralClosure A L →+* k)
    (u₀ v₀ u₁ v₁ : k)
    (point₀ : v₀ ^ 2 = Q.eval u₀) (point₁ : v₁ ^ 2 = Q.eval u₁)
    (projection₀ : e₀.comp target = evalPoint Q u₀ v₀ point₀)
    (projection₁ : e₁.comp target = evalPoint Q u₁ v₁ point₁)
    (distinct : RingHom.ker e₁ ≠ RingHom.ker e₀)
    (split : (pointIdeal P u v).map source = RingHom.ker e₀ * RingHom.ker e₁) :
    normalizedPointPullback (R := integralClosure (doubleCover Q) L)
        (j (xcoord P)) (j (ycoord P)) (j (scalar P u)) (j (scalar P v)) =
      (RingHom.ker (e₀.comp (normalizationOverringMap target target_compatible)) :
          FractionalIdeal (integralClosure (doubleCover Q) L)⁰ L) *
        (RingHom.ker (e₁.comp (normalizationOverringMap target target_compatible)) :
          FractionalIdeal (integralClosure (doubleCover Q) L)⁰ L) *
        (infinityPullback (R := integralClosure (doubleCover Q) L)
          (j (xcoord P)) (j (ycoord P)))⁻¹ := by
  let C := integralClosure (doubleCover Q) L
  let D := integralClosure A L
  letI : Algebra C D := (normalizationOverringMap target target_compatible).toAlgebra
  haveI : IsScalarTower C D L :=
    normalization_overring_scalar_tower target target_compatible
  obtain ⟨q₀, p₀, local₀, global₀, contraction₀⟩ :=
    normalization_overring_evaluation_primes Q second_injective target
      target_compatible e₀ u₀ v₀ point₀ projection₀
  obtain ⟨q₁, p₁, local₁, global₁, contraction₁⟩ :=
    normalization_overring_evaluation_primes Q second_injective target
      target_compatible e₁ u₁ v₁ point₁ projection₁
  have different : q₁ ≠ q₀ := by
    intro equal
    apply distinct
    rw [← local₁, ← local₀, equal]
  have split_primes : (pointIdeal P u v).map source = q₀.asIdeal * q₁.asIdeal := by
    rw [local₀, local₁]
    exact split
  have under₀ : q₀.asIdeal.under C = p₀.asIdeal := contraction₀
  have under₁ : q₁.asIdeal.under C = p₁.asIdeal := contraction₁
  have factorization := complete_split_point_factorization (R := C) (A := A) (L := L)
    P degree u v point coefficientMap j injective coefficients compatible source
    source_coordinates q₀ q₁ different split_primes p₀ p₁ under₀ under₁
  simpa only [global₀, global₁] using factorization

#print axioms actual_normalization_split_point_factorization

end
end BealCM.FiveFibre.ProjectiveCorrespondence
