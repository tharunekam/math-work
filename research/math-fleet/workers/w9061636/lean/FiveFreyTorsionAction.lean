import FiveFreyFixedInfinityAction
import FiveCurveTorsionModule

open Polynomial

namespace BealCM.RealCorrespondence

open BealCM.FiveFibre BealCM.FiveFibre.IntegralTower
open BealCM.FiveFibre.GeometricOdd BealCM.FiveFibre.InertiaSupport
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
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

/-- The normalized Frey correspondence induces its actual linear
endomorphism on all exponent-n affine curve classes. -/
def freyTorsionEndomorphism (n : ℕ) :
    Module.End (ZMod n) (curveTorsion Q n) :=
  curveTorsionMap Q n
    (freyClassCorrespondence P Q degree smooth A B r model square_root
      parameter_nonzero e constants)

theorem frey_torsion_endomorphism_class (n : ℕ) (x : curveTorsion Q n) :
    (freyTorsionEndomorphism P Q degree smooth A B r model square_root
        parameter_nonzero e constants n x).toMul.val =
      freyClassCorrespondence P Q degree smooth A B r model square_root
        parameter_nonzero e constants x.toMul.val := rfl

/-- The fixed-infinity coordinates construct genuine coefficient
actions commuting with the actual Frey torsion endomorphism. -/
theorem frey_fixed_infinity_torsion_equivariance
    (n : ℕ) (s shift scaleX scaleY : K)
    (nonzeroX : scaleX ≠ 0) (nonzeroY : scaleY ≠ 0) :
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
        freyTorsionEndomorphism P Q degree smooth A B r model square_root
            parameter_nonzero e constants n *
              curveTorsionMap Q n (classEquiv alpha).toMonoidHom =
          curveTorsionMap Q n (classEquiv alpha).toMonoidHom *
            freyTorsionEndomorphism P Q degree smooth A B r model square_root
              parameter_nonzero e constants n := by
  intro abscissa ordinate sigma fixedA fixedB fixedRoot fixedS
  obtain ⟨alpha, coefficients, square, commutes⟩ :=
    frey_fixed_infinity_equivariance P Q degree smooth A B r model square_root
      parameter_nonzero e constants s shift scaleX scaleY nonzeroX nonzeroY
      abscissa ordinate sigma fixedA fixedB fixedRoot fixedS
  refine ⟨alpha, coefficients, square, ?_⟩
  exact curve_torsion_maps_commute Q n
    (freyClassCorrespondence P Q degree smooth A B r model square_root
      parameter_nonzero e constants) (classEquiv alpha).toMonoidHom commutes

#print axioms freyTorsionEndomorphism
#print axioms frey_torsion_endomorphism_class
#print axioms frey_fixed_infinity_torsion_equivariance

end
end BealCM.RealCorrespondence
