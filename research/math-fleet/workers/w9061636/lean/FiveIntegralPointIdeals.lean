import FiveGenericOddPoints
import FiveHorizontalConjugatePair

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower FormalPicard

/-- Integral point ideals commute with genuine coefficient base change. -/
theorem point_ideal_basechange {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : R[X]) (Q : S[X]) (equation : P.map f = Q) (u v : R) :
    (pointIdeal P u v).map (doubleCoverMap f P Q equation) =
      pointIdeal Q (f u) (f v) := by
  have ordinate : doubleCoverMap f P Q equation (ycoord P) = ycoord Q := by
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, ycoord]
  have abscissa : doubleCoverMap f P Q equation (xcoord P) = xcoord Q := by
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, xcoord]
  have constant (r : R) : doubleCoverMap f P Q equation (scalar P r) = scalar Q (f r) := by
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, scalar]
  simp only [pointIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    map_sub, ordinate, abscissa, constant]

/-- Conjugation of an integral point ideal changes only the ordinate. -/
theorem point_ideal_conjugate {R : Type*} [CommRing R] (P : R[X]) (u v : R) :
    (pointIdeal P u v).map (starRingEnd (doubleCover P)) = pointIdeal P u (-v) := by
  have ordinate : starRingEnd (doubleCover P) (ycoord P - scalar P v) =
      -(ycoord P + scalar P v) := by
    change star (ycoord P - scalar P v) = -(ycoord P + scalar P v)
    apply QuadraticAlgebra.ext
    · change (0 - C v) + 0 * (1 - 0) = -(0 + C v)
      ring
    · change -(1 - 0 : R[X]) = -(1 + 0)
      ring
  have abscissa : starRingEnd (doubleCover P) (xcoord P - scalar P u) =
      xcoord P - scalar P u := by
    change star (xcoord P - scalar P u) = xcoord P - scalar P u
    apply QuadraticAlgebra.ext
    · change (X - C u) + 0 * (0 - 0) = X - C u
      ring
    · change -(0 - 0 : R[X]) = 0 - 0
      ring
  simp only [pointIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    ordinate, abscissa, Ideal.span_singleton_neg, map_neg, sub_neg_eq_add]

/-- The product of an integral point ideal and its true conjugate is
the monic abscissa ideal, including at branch sections. -/
theorem point_ideal_conjugate_pair {R : Type*} [CommRing R] (P : R[X]) (u v : R)
    (relation : v ^ 2 = P.eval u) (derivative : IsUnit (P.derivative.eval u)) :
    pointIdeal P u v * (pointIdeal P u v).map (starRingEnd (doubleCover P)) =
      Ideal.span {algebraMap R[X] (doubleCover P) (X - C u)} := by
  rw [point_ideal_conjugate]
  simpa [pointIdeal, xcoord, ycoord, scalar, map_sub] using
    horizontal_pair_on_model P u v relation derivative

/-- Any finite product of actual integral point ideals has the monic
conjugate projection required by the torsion specialization theorem. -/
theorem point_product_conjugate_pair {R k ι : Type*}
    [CommRing R] [Field k] [CharP k 5] [Fintype ι]
    (q : R →+* k) [IsLocalHom q] (P : R[X]) (model : P.map q = X ^ 5 - X)
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j)) :
    let I := Finset.univ.prod (fun j : ι => pointIdeal P (u j) (v j))
    I * I.map (starRingEnd (doubleCover P)) =
      Ideal.span {algebraMap R[X] (doubleCover P) (Finset.univ.prod (fun j : ι => X - C (u j)))} := by
  classical
  dsimp only
  have mapped : (Finset.univ.prod (fun j : ι => pointIdeal P (u j) (v j))).map (starRingEnd (doubleCover P)) =
      Finset.univ.prod (fun j : ι =>
        (pointIdeal P (u j) (v j)).map (starRingEnd (doubleCover P))) :=
    map_prod (Ideal.mapHom (starRingEnd (doubleCover P))) _ _
  rw [mapped, ← Finset.prod_mul_distrib]
  simp_rw [point_ideal_conjugate_pair P _ _ (points _) (odd_derivative_unit q P model _)]
  rw [Ideal.prod_span_singleton, map_prod]

#print axioms point_ideal_basechange
#print axioms point_ideal_conjugate
#print axioms point_ideal_conjugate_pair
#print axioms point_product_conjugate_pair
end
end BealCM.FiveFibre.GeometricOdd
