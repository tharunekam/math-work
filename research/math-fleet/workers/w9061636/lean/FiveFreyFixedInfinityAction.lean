import FiveFreyClassAction
import FiveFixedInfinityRingAction

open Polynomial

namespace BealCM.RealCorrespondence

open BealCM.FiveFibre BealCM.FiveFibre.IntegralTower
open BealCM.FiveFibre.GeometricOdd BealCM.FiveFibre.InertiaSupport
noncomputable section

/-- The actual fixed-infinity model constructs the full curve-ring
action and proves commutation with the genuine Frey class endomorphism
directly from the coefficient automorphism. -/
theorem frey_fixed_infinity_equivariance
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
    (s shift scaleX scaleY : K) (nonzeroX : scaleX ≠ 0) (nonzeroY : scaleY ≠ 0) :
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := g.comp (scalar P)
    let U := g (xcoord P)
    let V := g (ycoord P)
    e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (xcoord Q)) =
      c shift + c scaleX / (U - c s) →
    e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (ycoord Q)) =
      c scaleY * V / (U - c s) ^ 3 →
    ∀ sigma : coefficientStabilizer P,
      sigma.val A = A → sigma.val B = B → sigma.val r = r → sigma.val s = s →
      ∃ alpha : doubleCover Q ≃+* doubleCover Q,
        (∀ z, alpha (scalar Q z) = scalar Q (sigma.val z)) ∧
        (∀ z, coefficientFunctionFieldAction P sigma
            (e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) z)) =
          e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (alpha z))) ∧
        ∀ D : ClassGroup (doubleCover Q),
          freyClassCorrespondence P Q degree smooth A B r model square_root
              parameter_nonzero e constants (classEquiv alpha D) =
            classEquiv alpha
              (freyClassCorrespondence P Q degree smooth A B r model square_root
                parameter_nonzero e constants D) := by
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let c := g.comp (scalar P)
  let U := g (xcoord P)
  let V := g (ycoord P)
  intro abscissa ordinate sigma fixedA fixedB fixedRoot fixedS
  let Phi := coefficientFunctionFieldAction P sigma
  obtain ⟨fixedU, fixedV, coefficient_square⟩ := coefficient_function_coordinates P sigma
  obtain ⟨b_nonzero, d_nonzero, alpha, source_square, coefficient_action, affineX, affineY⟩ :=
    fixed_infinity_curve_ring_action Q e c constants sigma.val Phi coefficient_square
      U V fixedU fixedV s shift scaleX scaleY fixedS nonzeroX nonzeroY abscissa ordinate
  refine ⟨alpha, coefficient_action, source_square, ?_⟩
  intro D
  exact frey_class_correspondence_semilinear P Q degree smooth A B r model square_root
    parameter_nonzero e constants sigma fixedA fixedB fixedRoot alpha source_square
    coefficient_action
    (sigma.val shift - (sigma.val scaleX / scaleX) * shift)
    (sigma.val scaleX / scaleX) (sigma.val scaleY / scaleY)
    b_nonzero d_nonzero affineX affineY D

#print axioms frey_fixed_infinity_equivariance

end
end BealCM.RealCorrespondence
