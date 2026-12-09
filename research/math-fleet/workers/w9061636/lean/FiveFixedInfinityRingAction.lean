import FiveFixedInfinityCoordinates
import FiveAffineCurveRestriction

open Polynomial

namespace BealCM.RealCorrespondence

open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

/-- The actual fixed-infinity function-field coordinates induce a
genuine full coordinate-ring action for every coefficient automorphism
fixing the exceptional root. The affine multipliers are derived here. -/
theorem fixed_infinity_curve_ring_action
    {K F : Type*} [Field K] [Field F]
    (P : K[X]) [IsDomain (doubleCover P)]
    (e : FractionRing (doubleCover P) ≃+* F) (c : K →+* F)
    (constants : ∀ z,
      e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P z)) = c z)
    (sigma : K ≃+* K) (Phi : F ≃+* F)
    (coefficient_square : ∀ z, Phi (c z) = c (sigma z))
    (U V : F) (fixedU : Phi U = U) (fixedV : Phi V = V)
    (s shift scaleX scaleY : K) (fixedS : sigma s = s)
    (nonzeroX : scaleX ≠ 0) (nonzeroY : scaleY ≠ 0)
    (abscissa :
      e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P)) =
        c shift + c scaleX / (U - c s))
    (ordinate :
      e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P)) =
        c scaleY * V / (U - c s) ^ 3) :
    let a := sigma shift - (sigma scaleX / scaleX) * shift
    let b := sigma scaleX / scaleX
    let d := sigma scaleY / scaleY
    b ≠ 0 ∧ d ≠ 0 ∧
      ∃ alpha : doubleCover P ≃+* doubleCover P,
        (∀ z, Phi (e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) z)) =
          e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (alpha z))) ∧
        (∀ z, alpha (scalar P z) = scalar P (sigma z)) ∧
        alpha (xcoord P) = scalar P a + scalar P b * xcoord P ∧
        alpha (ycoord P) = scalar P d * ycoord P := by
  let a := sigma shift - (sigma scaleX / scaleX) * shift
  let b := sigma scaleX / scaleX
  let d := sigma scaleY / scaleY
  let j := e.toRingHom.comp
    (algebraMap (doubleCover P) (FractionRing (doubleCover P)))
  have injective : Function.Injective j :=
    e.injective.comp (IsFractionRing.injective _ _)
  have b_nonzero : b ≠ 0 := by
    apply div_ne_zero _ nonzeroX
    simpa only [map_zero] using sigma.injective.ne nonzeroX
  have d_nonzero : d ≠ 0 := by
    apply div_ne_zero _ nonzeroY
    simpa only [map_zero] using sigma.injective.ne nonzeroY
  have coefficient_action (z : K) :
      Phi (j (scalar P z)) = j (scalar P (sigma z)) := by
    change Phi (e (algebraMap (doubleCover P) (FractionRing (doubleCover P))
      (scalar P z))) = e (algebraMap (doubleCover P) (FractionRing (doubleCover P))
        (scalar P (sigma z)))
    rw [constants, coefficient_square, constants]
  obtain ⟨hx, hy⟩ := fixed_infinity_semilinear_coordinates c sigma Phi coefficient_square
    U V fixedU fixedV s shift scaleX scaleY fixedS nonzeroX nonzeroY
  have hx' : Phi (j (xcoord P)) =
      c (sigma shift) + c b * (j (xcoord P) - c shift) := by
    simpa only [← abscissa] using hx
  have hy' : Phi (j (ycoord P)) = c d * j (ycoord P) := by
    simpa only [← ordinate] using hy
  have affineX : Phi (j (xcoord P)) =
      j (scalar P a) + j (scalar P b) * j (xcoord P) := by
    change Phi (j (xcoord P)) =
      e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P a)) +
        e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P b)) *
          j (xcoord P)
    rw [constants, constants]
    dsimp only [a]
    rw [map_sub, map_mul]
    linear_combination hx'
  have affineY : Phi (j (ycoord P)) = j (scalar P d) * j (ycoord P) := by
    change Phi (j (ycoord P)) =
      e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P d)) *
        j (ycoord P)
    rw [constants]
    exact hy'
  obtain ⟨alpha, square, coefficient, x, y⟩ :=
    affine_curve_action_of_units P j injective sigma Phi coefficient_action
      a b d b_nonzero d_nonzero affineX affineY
  exact ⟨b_nonzero, d_nonzero, alpha, fun z => (square z).symm, coefficient, x, y⟩

#print axioms fixed_infinity_curve_ring_action

end
end BealCM.RealCorrespondence
