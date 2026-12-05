prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas

namespace MathFleet.W104.SlopeFourDerivative
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

/-- Clearing the derivative of y³/x⁵ at increment one gives a polynomial
in the translation-invariants t=x+y and z=x(x+1). -/
theorem cleared_numerator (x y : K) :
    y^3*(x+1)^5+(y+1)^3*x^5 =
      let t:=x+y
      let z:=x^2+x
      z^3+t*(z^3+z^2)+t^2*z+t^3*(z^2+z+1) := by grind

/-- The determinant of the sum of the two rank-one tangent maps. -/
theorem rank_one_det (a b c d p q r s : K) :
    (a*p+c*r)*(b*q+d*s)+(a*q+c*s)*(b*p+d*r) =
    (a*d+b*c)*(p*s+q*r) := by grind

/-- The numerator of the target-direction determinant after clearing poles. -/
theorem target_det (u v : K) :
    v^8*(u+1)^8+u^8*(v+1)^8=(u+v)^8 := by grind

/-- The derivative Jacobian has numerator t^9; poles and the real inputs
are the only exceptions to the displayed nonsingularity argument. -/
theorem jacobian_numerator (u v : K) :
    (v^8*(u+1)^8+u^8*(v+1)^8)*(v*(u+1)+u*(v+1))=(u+v)^9 := by
  rw [target_det]
  grind

#print axioms cleared_numerator
#print axioms rank_one_det
#print axioms target_det
#print axioms jacobian_numerator
end MathFleet.W104.SlopeFourDerivative
