import Mathlib

namespace W9061577.FlexSpread

/-- Clearing the duplication formula at the seed's zero abscissa. -/
theorem duplication_abscissa (n x : ℚ) :
    (3*x^2-2*x)^2+4*(1-2*x)*(x^3-x^2+n^2)=x^4-8*n^2*x+4*n^2 := by ring

/-- A rational root of the monic duplication polynomial would be integral and reduce to a root here. -/
theorem no_half_mod_29 : ∀ x : ZMod 29, x^4-8*(210768 : ZMod 29)^2*x+4*(210768 : ZMod 29)^2 ≠ 0 := by
  decide +kernel

/-- If s=(u+v)x, the spread equals the square of the relative slope difference. -/
theorem homogeneous_spread (u v x : ℚ) :
    4*((u^3+v^3)*x^3)-((u+v)*x)^3 = 3*(u+v)*x^3*(u-v)^2 := by ring

/-- Clearing all denominators in the flex parameter. -/
theorem chord_parameter {n y k w s : ℚ}
    (hy : y ≠ 0)
    (ww : 2*w=k+y^2+1) (kk : k^2=(y^2+1)^2-8*n*y)
    (ss : 8*y*s=(3*y^2-1)*k-(3*y^4-6*y^2+12*n*y-1)) :
    2*w*s=2*w*y-n*(3*w+3*y^2-1) := by
  apply (mul_left_cancel₀ (show 4*y ≠ 0 from mul_ne_zero (by norm_num) hy))
  linear_combination w*ss + ((3*y^2-1)*(k-y^2-1)/2)*ww + ((3*y^2-1)/2)*kk

end W9061577.FlexSpread
