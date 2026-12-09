import FiveFreyClassCorrespondence
import FiveNormalizedClassAction
import FiveRealCorrespondenceEquivariance

open Polynomial

namespace BealCM.RealCorrespondence

open BealCM.FiveFibre BealCM.FiveFibre.IntegralTower
open BealCM.FiveFibre.GeometricOdd BealCM.FiveFibre.InertiaSupport
noncomputable section

/-- The actual irreducible Frey correspondence commutes with every
coefficient automorphism fixing its parameters and chosen real square
root, on a fixed-infinity odd model with the displayed affine action. -/
theorem frey_class_correspondence_semilinear
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P Q : K[X]) [IsDomain (doubleCover P)] [IsDedekindDomain (doubleCover Q)]
    (degree : Q.natDegree = 5)
    (smooth : ∀ u v : K, v ^ 2 = Q.eval u →
      Q.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (A B r : K) (model : P = freyValue (C A) (C B) X)
    (square_root : r ^ 2 = 5) (parameter_nonzero : A ≠ 0)
    (e : FractionRing (doubleCover Q) ≃+* FractionRing (doubleCover P))
    (constants : ∀ a : K,
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (scalar Q a)) =
        algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P a))
    (sigma : coefficientStabilizer P)
    (fixedA : sigma.val A = A) (fixedB : sigma.val B = B)
    (fixedRoot : sigma.val r = r)
    (alpha : doubleCover Q ≃+* doubleCover Q)
    (source_square : ∀ z : doubleCover Q,
      coefficientFunctionFieldAction P sigma
          (e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) z)) =
        e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (alpha z)))
    (coefficient_action : ∀ c, alpha (scalar Q c) = scalar Q (sigma.val c))
    (a b d : K) (nonzeroB : b ≠ 0) (nonzeroD : d ≠ 0)
    (abscissa : alpha (xcoord Q) = scalar Q a + scalar Q b * xcoord Q)
    (ordinate : alpha (ycoord Q) = scalar Q d * ycoord Q)
    (D : ClassGroup (doubleCover Q)) :
    freyClassCorrespondence P Q degree smooth A B r model square_root parameter_nonzero
        e constants (classEquiv alpha D) =
      classEquiv alpha
        (freyClassCorrespondence P Q degree smooth A B r model square_root parameter_nonzero
          e constants D) := by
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
  have same_coefficients (z : K) :
      algebraMap F L
        (e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (scalar Q z))) =
      second (e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (scalar Q z))) := by
    rw [constants z, specification.2.1 z]
    rw [IsScalarTower.algebraMap_apply K F L,
      IsScalarTower.algebraMap_apply K (doubleCover P) F]
    rfl
  let Phi := coefficientFunctionFieldAction P sigma
  let Gamma := correspondenceCoefficientEquiv P A r sigma fixedA fixedRoot
  have first_square (z : F) : Gamma (algebraMap F L z) = algebraMap F L (Phi z) :=
    correspondence_coefficient_first_projection P A r sigma fixedA fixedRoot z
  have second_coefficients (z : K) :
      second (algebraMap (doubleCover P) F (scalar P z)) =
        algebraMap F L (algebraMap (doubleCover P) F (scalar P z)) := by
    rw [specification.2.1 z, IsScalarTower.algebraMap_apply K F L,
      IsScalarTower.algebraMap_apply K (doubleCover P) F]
    rfl
  have second_square (z : F) : Gamma (second z) = second (Phi z) :=
    RingHom.congr_fun
      (correspondence_second_projection_equivariant P A B r sigma fixedA fixedB fixedRoot
        second second_coefficients specification.2.2.1 specification.2.2.2.1) z
  change normalizedClassCorrespondence Q degree smooth e (algebraMap F L) second
      finite same_coefficients (classEquiv alpha D) =
    classEquiv alpha
      (normalizedClassCorrespondence Q degree smooth e (algebraMap F L) second
        finite same_coefficients D)
  exact normalized_class_correspondence_semilinear Q degree smooth e
    (algebraMap F L) second finite same_coefficients alpha sigma.val Phi Gamma source_square
    first_square second_square coefficient_action a b d nonzeroB nonzeroD abscissa ordinate D

#print axioms frey_class_correspondence_semilinear

end
end BealCM.RealCorrespondence
