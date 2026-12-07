import Mathlib

namespace W9061577.SingularReduction

/-- In residue characteristic at least five with a*b*n nonzero, the first
two singular-point equations and the last homogeneous partial determine x
over the base field. -/
theorem rational_coordinate {K : Type*} [CommRing K] (a b n x y : K)
    (hx : 3*a*x^2=b) (hy : 3*y^2=1) (hz : 2*(y-b*x)=3*n) :
    36*a*b*n*x=4*a-4*b^3-27*a*n^2 := by
  linear_combination -3*a*(2*y+2*b*x+3*n)*hz+4*a*hy-4*b^2*hx

/-- The third root in y through a double root is a smooth affine residue,
with derivative exactly -3. Multiplication by three in the equation allows
the polynomial identity to be verified over every commutative ring. -/
theorem smooth_third_root {K : Type*} [CommRing K] (a b n x y : K)
    (hx : 3*a*x^2=b) (hy : 3*y^2=1) (hz : 2*(y-b*x)=3*n) :
    3*(a*x^3-(-2*y)^3-b*x+(-2*y)-n)=0 ∧ -3*(-2*y)^2+1=-3 := by
  constructor
  · linear_combination x*hx+8*y*hy+hz
  · linear_combination -4*hy

end W9061577.SingularReduction
