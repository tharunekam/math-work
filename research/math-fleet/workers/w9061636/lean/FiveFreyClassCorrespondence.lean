import FiveNormalizedClassCorrespondence
import FiveCorrespondenceSecondFinite

open Polynomial
namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

/-- The generic quadratic Frey correspondence gives an actual class
endomorphism on any specified birational smooth odd model. -/
def freyClassCorrespondence
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P Q : K[X]) [IsDomain (doubleCover P)] [IsDedekindDomain (doubleCover Q)]
    (degree : Q.natDegree = 5)
    (smooth : ∀ u v : K, v ^ 2 = Q.eval u →
      Q.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (A B r : K)
    (model : P = freyValue (C A) (C B) X)
    (square_root : r ^ 2 = 5) (parameter_nonzero : A ≠ 0)
    (e : FractionRing (doubleCover Q) ≃+* FractionRing (doubleCover P))
    (constants : ∀ a : K,
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (scalar Q a)) =
        algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P a)) :
    ClassGroup (doubleCover Q) →* ClassGroup (doubleCover Q) := by
  let F := FractionRing (doubleCover P)
  let q := functionCorrespondencePolynomial P A r
  have : Fact (Irreducible q) :=
    ⟨function_correspondence_irreducible P A B r model square_root parameter_nonzero⟩
  let L := AdjoinRoot q
  have projections := frey_two_finite_function_projections P A B r model
    square_root parameter_nonzero
  let second : F →+* L := Classical.choose projections.2.2
  have specification := Classical.choose_spec projections.2.2
  have finite : letI : Algebra F L := second.toAlgebra; FiniteDimensional F L :=
    specification.2.2.2.2
  have coefficients (a : K) :
      algebraMap F L
        (e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (scalar Q a))) =
      second (e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (scalar Q a))) := by
    rw [constants a, specification.2.1 a]
    rw [IsScalarTower.algebraMap_apply K F L,
      IsScalarTower.algebraMap_apply K (doubleCover P) F]
    rfl
  exact normalizedClassCorrespondence Q degree smooth e
    (algebraMap F L) second finite coefficients

#print axioms freyClassCorrespondence

end
end BealCM.RealCorrespondence
