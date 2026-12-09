import FiveLocalQuadraticMinpoly
import FiveRealCorrespondenceField

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd BealCM.RealCorrespondence
noncomputable section

/-- The actual Frey correspondence root has the displayed local
minimal polynomial whenever the source coordinates lie in the source
order and the quadratic leading coefficient is a unit there. -/
theorem correspondence_local_minpoly
    {R K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K]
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
      algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P)) :
    let q := functionCorrespondencePolynomial P A r
    let b := (↑leading⁻¹ : R) *
      (-(root + 1) * v + (root - 3) * s ^ 3 + (root + 5) * a)
    let c := (↑leading⁻¹ : R) *
      ((root - 1) * s * v + (root - 1) * s ^ 4 + (3 * root + 5) * a * s)
    IsIntegral R (AdjoinRoot.root q) ∧
      minpoly R (AdjoinRoot.root q) = X ^ 2 + C b * X + C c ∧
      (AdjoinRoot.powerBasis (Fact.out : Irreducible q).ne_zero).dim = 2 := by
  let F := FractionRing (doubleCover P)
  let f := algebraMap R F
  let q := functionCorrespondencePolynomial P A r
  let B := -(root + 1) * v + (root - 3) * s ^ 3 + (root + 5) * a
  let C₀ := (root - 1) * s * v + (root - 1) * s ^ 4 + (3 * root + 5) * a * s
  let b := (↑leading⁻¹ : R) * B
  let c := (↑leading⁻¹ : R) * C₀
  have cancel (t : R) : f (leading : R) * f ((↑leading⁻¹ : R) * t) = f t := by
    rw [← _root_.map_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have coefficient_presentation :
      q = C (f (4 * s ^ 2)) * X ^ 2 + C (f B) * X + C (f C₀) := by
    dsimp [q, functionCorrespondencePolynomial]
    rw [← image_a, ← image_root, ← image_s, ← image_v]
    simp only [f, B, C₀, _root_.map_add, _root_.map_sub, _root_.map_neg,
      _root_.map_mul, _root_.map_pow, _root_.map_one, _root_.map_ofNat]
  have presentation :
      q = C (f (leading : R)) *
        (X ^ 2 + C b * X + C c).map f := by
    rw [coefficient_presentation]
    symm
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    calc
      C (f (leading : R)) * (X ^ 2 + C (f b) * X + C (f c)) =
          C (f (leading : R)) * X ^ 2 +
            C (f (leading : R) * f b) * X + C (f (leading : R) * f c) := by
        simp only [_root_.map_mul]
        ring
      _ = C (f (4 * s ^ 2)) * X ^ 2 + C (f B) * X + C (f C₀) := by
        rw [show f (leading : R) * f b = f B from cancel B,
          show f (leading : R) * f c = f C₀ from cancel C₀, leading_value]
  exact adjoin_root_local_quadratic_minpoly q leading b c presentation

#print axioms correspondence_local_minpoly

end
end BealCM.FiveFibre.ProjectiveCorrespondence
