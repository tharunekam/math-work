module
prelude
public import Init.Grind

@[expose] public section
namespace Erdos41.GapCrossRatioAlgebra
open Lean Grind

def form {K : Type} [CommRing K] (t x y z w : K) : K :=
  (x-z)*(y-w)-t*(x-w)*(y-z)

def bracket {K : Type} [CommRing K] (a b c d x y : K) : K :=
  (a*x+b)*(c*y+d)-(a*y+b)*(c*x+d)

theorem bracket_factor {K : Type} [CommRing K] (a b c d x y : K) :
    bracket a b c d x y = (a*d-b*c)*(x-y) := by
  unfold bracket
  grind only

/-- The cleared cross-ratio equation transforms by the square
of the determinant of any common linear fractional change. -/
theorem fractional {K : Type} [CommRing K] (a b c d t x y z w : K) :
    bracket a b c d x z * bracket a b c d y w -
      t * bracket a b c d x w * bracket a b c d y z =
    (a*d-b*c)^2 * form t x y z w := by
  simp only [bracket_factor, form]
  grind only

/-- Cyclic conjugation of the quartic chart sends the cross ratio
t to t/(t-1), with no division needed in this certificate. -/
theorem quartic_rotation {K : Type} [CommRing K] (t x y z w : K) :
    (t-1)*(y-w)*(z-x)-t*(y-x)*(z-w) = form t x y z w := by
  unfold form
  grind only

/-- The corresponding cubic cross-ratio index sends t to (t-1)/t. -/
theorem cubic_rotation {K : Type} [CommRing K] (t x y z : K) :
    t*(y-x)-(t-1)*(z-x) = -((x-z)-t*(y-z)) := by grind only

def denominator {K : Type} [CommRing K] (t y z : K) : K := (1-t)*y+t*z-1
def numerator {K : Type} [CommRing K] (t y z : K) : K := y*z+(t-1)*z-t*y

/-- Coefficients of the first coordinate in the affine equation. -/
theorem isolate {K : Type} [CommRing K] (t x y z : K) :
    form t x y z 1 = denominator t y z * x - numerator t y z := by
  unfold form denominator numerator
  grind only

/-- The numerator has no curve component in common with the
denominator at t distinct from 0 and 1. This identity identifies
their intersection points algebraically. -/
theorem divisor_remainder {K : Type} [CommRing K] (t y z : K) :
    t*numerator t y z-(t-1)*(y-1)^2 = (y+t-1)*denominator t y z := by
  unfold numerator denominator
  grind only

end Erdos41.GapCrossRatioAlgebra

#print axioms Erdos41.GapCrossRatioAlgebra.fractional
#print axioms Erdos41.GapCrossRatioAlgebra.quartic_rotation
#print axioms Erdos41.GapCrossRatioAlgebra.cubic_rotation
#print axioms Erdos41.GapCrossRatioAlgebra.isolate
#print axioms Erdos41.GapCrossRatioAlgebra.divisor_remainder
