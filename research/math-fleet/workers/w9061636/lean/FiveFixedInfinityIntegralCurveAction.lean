import FiveFixedInfinityAffineCoefficients
import FiveDoubleCoverHomExt

open Polynomial

namespace BealCM.FiveFibre.IntegralTower

open GeometricOdd BealCM.RealCorrespondence
noncomputable section

/-- The unit affine formulas restrict the actual function-field action
to the full integral odd model. -/
theorem fixed_infinity_integral_curve_action
    {R K : Type*} [CommRing R] [Field K]
    (P : R[X]) (j : doubleCover P →+* K) (injective : Function.Injective j)
    (f : R →+* K) (scalarImage : ∀ a, j (scalar P a) = f a)
    (sigma : R ≃+* R) (Phi : K ≃+* K)
    (coefficients : ∀ a, Phi (f a) = f (sigma a))
    (A D l m q : Rˣ) (lambda d : R) (t v : K)
    (denominator : f (A : R) + f lambda * t ≠ 0)
    (centre : sigma (A : R) = (q : R) * (A : R) + sigma lambda * (l : R) * d)
    (scale : (q : R) * lambda = sigma lambda * (l : R))
    (abscissa : Phi t = f (l : R) * (t - f d))
    (ordinate : Phi v = f (m : R) * v)
    (imageX : j (xcoord P) =
      f (D : R) * f (A : R) * t / (f (A : R) + f lambda * t))
    (imageY : j (ycoord P) =
      f (D : R) ^ 2 * f (A : R) ^ 5 * v /
        (f (A : R) + f lambda * t) ^ 3) :
    ∃ alpha : doubleCover P ≃+* doubleCover P,
      (∀ z, j (alpha z) = Phi (j z)) ∧
      (∀ a, alpha (scalar P a) = scalar P (sigma a)) ∧
      alpha (xcoord P) =
        scalar P (fixedActionTranslation sigma A D l q d) +
          scalar P (fixedActionXMultiplier sigma A D l q : R) * xcoord P ∧
      alpha (ycoord P) =
        scalar P (fixedActionYMultiplier sigma A D m q : R) * ycoord P := by
  obtain ⟨actionX, actionY⟩ :=
    fixed_infinity_integral_coordinate_action f sigma Phi coefficients
      A D l m q lambda d t v denominator centre scale abscissa ordinate
  apply affine_curve_action_with_units P j injective sigma Phi
    (fun a => by rw [scalarImage, coefficients, scalarImage])
    (fixedActionTranslation sigma A D l q d)
    (fixedActionXMultiplier sigma A D l q) (fixedActionYMultiplier sigma A D m q)
  · simpa only [scalarImage, imageX] using actionX
  · simpa only [scalarImage, imageY] using actionY

/-- Coefficient reduction of the actual full affine action commutes on
the whole double cover once its three coordinate formulas commute. -/
theorem affine_curve_reduction_square
    {R k : Type*} [CommRing R] [CommRing k]
    (P : R[X]) (Q : k[X]) (red : R →+* k) (polynomial : P.map red = Q)
    (sigma : R ≃+* R) (alpha : doubleCover P ≃+* doubleCover P)
    (gamma : doubleCover Q ≃+* doubleCover Q)
    (a b d : R)
    (inertia : ∀ r, red (sigma r) = red r)
    (coefficients : ∀ r, alpha (scalar P r) = scalar P (sigma r))
    (abscissa : alpha (xcoord P) = scalar P a + scalar P b * xcoord P)
    (ordinate : alpha (ycoord P) = scalar P d * ycoord P)
    (closedCoefficients : ∀ s, gamma (scalar Q s) = scalar Q s)
    (closedAbscissa :
      gamma (xcoord Q) = scalar Q (red a) + scalar Q (red b) * xcoord Q)
    (closedOrdinate : gamma (ycoord Q) = scalar Q (red d) * ycoord Q) :
    (doubleCoverMap red P Q polynomial).comp alpha.toRingHom =
      gamma.toRingHom.comp (doubleCoverMap red P Q polynomial) := by
  let reduction := doubleCoverMap red P Q polynomial
  have reduceScalar (r : R) : reduction (scalar P r) = scalar Q (red r) := by
    apply QuadraticAlgebra.ext <;> simp [reduction, doubleCoverMap, scalar]
  have reduceX : reduction (xcoord P) = xcoord Q := by
    apply QuadraticAlgebra.ext <;> simp [reduction, doubleCoverMap, xcoord]
  have reduceY : reduction (ycoord P) = ycoord Q := by
    apply QuadraticAlgebra.ext <;> simp [reduction, doubleCoverMap, ycoord]
  apply double_cover_hom_ext P
  · intro r
    change reduction (alpha (scalar P r)) = gamma (reduction (scalar P r))
    rw [coefficients, reduceScalar, reduceScalar, inertia, closedCoefficients]
  · change reduction (alpha (xcoord P)) = gamma (reduction (xcoord P))
    rw [abscissa, map_add, map_mul, reduceScalar, reduceScalar, reduceX, closedAbscissa]
  · change reduction (alpha (ycoord P)) = gamma (reduction (ycoord P))
    rw [ordinate, map_mul, reduceScalar, reduceY, closedOrdinate]

#print axioms fixed_infinity_integral_curve_action
#print axioms affine_curve_reduction_square

end
end BealCM.FiveFibre.IntegralTower
