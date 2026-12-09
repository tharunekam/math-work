import Mathlib
import PlanarGram

namespace Erdos132.TrapezoidProduct

open Erdos132.PlanarGram

/-- The equal-leg, equal-diagonal Gram determinant factors into two terms. -/
theorem gram_factor (a d x y : ℝ) :
    gramPolynomial a d x y d a =
      2 * (2*a + 2*d - x - y) * (x*y - (d-a)^2) := by
  unfold gramPolynomial
  ring

/-- Equal opposite sides and two maximal equal diagonals determine the product
of the other two squared side lengths. -/
theorem squared_product {A B C E : Plane} {a d : ℝ}
    (side_positive : 0 < a)
    (first_side : sqDist A B = a) (second_side : sqDist C E = a)
    (first_diagonal : sqDist A C = d) (second_diagonal : sqDist B E = d)
    (first_bound : sqDist A E ≤ d) (second_bound : sqDist B C ≤ d) :
    sqDist A E * sqDist B C = (d-a)^2 := by
  have gram := gram_eq_zero A B C E
  rw [first_side, second_side, first_diagonal, second_diagonal, gram_factor] at gram
  have positive : 0 < 2 * (2*a + 2*d - sqDist A E - sqDist B C) := by
    linarith only [side_positive, first_bound, second_bound]
  exact sub_eq_zero.mp ((mul_eq_zero.mp gram).resolve_left (ne_of_gt positive))

/-- The positive square root gives the ordinary-length product used by the
finite trapezoid constraints. -/
theorem product {A B C E : Plane} {L D : ℝ}
    (side_positive : 0 < L) (diameter_larger : L < D)
    (first_side : sqDist A B = L^2) (second_side : sqDist C E = L^2)
    (first_diagonal : sqDist A C = D^2) (second_diagonal : sqDist B E = D^2)
    (first_bound : sqDist A E ≤ D^2) (second_bound : sqDist B C ≤ D^2) :
    dist A E * dist B C = D^2-L^2 := by
  have squared := squared_product (pow_pos side_positive 2)
    first_side second_side first_diagonal second_diagonal first_bound second_bound
  have squares : (dist A E * dist B C)^2 = (D^2-L^2)^2 := by
    simpa only [sqDist, mul_pow] using squared
  have difference_positive : 0 < D^2-L^2 := by
    have positive := mul_pos (sub_pos.mpr diameter_larger)
      (show 0 < D+L by linarith only [side_positive, diameter_larger])
    nlinarith only [positive]
  have product_nonnegative : 0 ≤ dist A E * dist B C :=
    mul_nonneg dist_nonneg dist_nonneg
  have factor : (dist A E * dist B C - (D^2-L^2)) *
      (dist A E * dist B C + (D^2-L^2)) = 0 := by
    linear_combination squares
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right
    (ne_of_gt (add_pos_of_nonneg_of_pos product_nonnegative difference_positive)))

/-- Positive pairs with a common product reverse strict order. -/
theorem partner_order {x y x' y' : ℝ}
    (first_positive : 0 < x) (second_positive : 0 < y')
    (same_product : x*y = x'*y') (first_order : x < x') : y' < y := by
  by_contra! contrary
  have weak := mul_le_mul_of_nonneg_left contrary first_positive.le
  have strict := mul_lt_mul_of_pos_right first_order second_positive
  linarith only [same_product, weak, strict]

end Erdos132.TrapezoidProduct

#print axioms Erdos132.TrapezoidProduct.gram_factor
#print axioms Erdos132.TrapezoidProduct.squared_product
#print axioms Erdos132.TrapezoidProduct.product
#print axioms Erdos132.TrapezoidProduct.partner_order
