prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas

namespace MathFleet.W104.SlopeTwoDerivative
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

/-- Cleared derivative of y/x³ at increment one. Here y=x^Q. -/
theorem numerator (x y : K) :
    y*(x+1)^3+(y+1)*x^3=(x+y+1)*(x^2+x)+(x+y) := by grind

/-- With u=x²+x and t=x+y the conjugate of u is U=u+t²+t. After clearing
    u⁴U⁴ in the derivative Jacobian its determinant is t⁵. -/
theorem jacobian {u U t : K} (hc : U=u+t^2+t) :
    t*((U+1)*U+t)+(u+1)*u*t=t^5 := by
  rw [hc]
  grind

/-- The two conjugate u-cubics at t=1 have no common root along b+c=1. -/
theorem resultant_at_one {b c u : K} (hbc : b+c=1)
    (h1 : b*u^3+1=0) (h2 : c*u^3+1=0) : False := by
  have h : u^3=0 := by
    calc u^3=(b+c)*u^3 := by rw [hbc]; grind
         _=0 := by grind
  rw [h] at h1
  grind

#print axioms numerator
#print axioms jacobian
#print axioms resultant_at_one
end MathFleet.W104.SlopeTwoDerivative
