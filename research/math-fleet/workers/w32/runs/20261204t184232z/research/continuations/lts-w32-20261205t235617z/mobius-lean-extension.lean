import Mathlib

namespace Fleet661

-- Polynomial core of real inversion, independent of division and nonzero hypotheses.
theorem inversion_difference_numerator_norm (x y u v : ℝ) :
    ((u^2 + v^2)*x - (x^2 + y^2)*u)^2 +
      ((u^2 + v^2)*y - (x^2 + y^2)*v)^2 =
    (x^2 + y^2)*(u^2 + v^2)*((x-u)^2 + (y-v)^2) := by
  ring

-- The reciprocal-center bisector after clearing both positive radial denominators.
theorem reciprocal_center_bisector_polynomial (x y u v X Y : ℝ) :
    (x^2+y^2)*(u^2+v^2) *
      ((X^2+Y^2) - (X^2+Y^2)) +
      (u^2+v^2) * (1-2*(X*x+Y*y)) -
      (x^2+y^2) * (1-2*(X*u+Y*v)) =
    (u^2+v^2)-(x^2+y^2) -
      2*(X*(x*(u^2+v^2)-u*(x^2+y^2)) +
         Y*(y*(u^2+v^2)-v*(x^2+y^2))) := by
  ring

-- Cramer's rule numerator identity used in exact candidate enumeration.
theorem mobius_cramer_first (a b c d e f : ℝ) :
    a*(e*d-b*f)+b*(a*f-e*c) = e*(a*d-b*c) := by
  ring

theorem mobius_cramer_second (a b c d e f : ℝ) :
    c*(e*d-b*f)+d*(a*f-e*c) = f*(a*d-b*c) := by
  ring

end Fleet661
