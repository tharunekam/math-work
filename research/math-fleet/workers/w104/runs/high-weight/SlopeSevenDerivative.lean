prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas

namespace MathFleet.W104.SlopeSevenDerivative
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

/-- Translation-invariant numerator for x^(3Q-4), where y=x^Q, t=x+y and u=x²+x. -/
theorem cleared_numerator (x y : K) (t u : K) (ht : t=x+y) (hu : u=x^2+x) :
    y^3*(x+1)^4+(y+1)^3*x^4 =
      u^3+(t^2+t)*u^2+t^2*u+t^3 := by
  subst t
  subst u
  grind

/-- The numerator in the only possibly nonzero partial derivative is (y+x²)². -/
theorem jacobian_numerator (x y : K) :
    y^2*(x+1)^4+(y+1)^2*x^4=(y+x^2)^2 := by grind

/-- At relative trace one the z-polynomials for the two conjugate outputs on
    the chosen output line have no common root. This verifies the nonzero
    specialization of the resultant without calculating its coefficients. -/
theorem resultant_at_one {b c z : K} (hbc : b+c=1)
    (hf : b*z^4+z^3+z+1=0) (hg : c*z^4+z^3+z+1=0) : False := by
  have h0 : z^4=0 := by
    calc
      z^4=(b+c)*z^4 := by rw [hbc]; grind
      _=0 := by grind
  have h1 : z=0 := by grind
  rw [h1] at hf
  grind

#print axioms cleared_numerator
#print axioms jacobian_numerator
#print axioms resultant_at_one
end MathFleet.W104.SlopeSevenDerivative
