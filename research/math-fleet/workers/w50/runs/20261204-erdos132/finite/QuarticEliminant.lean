import Init

namespace Erdos132.QuarticEliminant
open Lean.Grind
universe u
variable {R : Type u} [CommRing R]

def value (a b c d e x : R) : R := a*x^4+b*x^3+c*x^2+d*x+e
def slope (a b c d x : R) : R := 4*a*x^3+3*b*x^2+2*c*x+d

/-- Eliminating the quartic and cubic leading terms yields a quadratic. -/
theorem eliminate (a b c d e x : R) :
    (8*a*c-3*b^2)*x^2+(12*a*d-2*b*c)*x+(16*a*e-b*d)=
      16*a*value a b c d e x-(4*a*x+b)*slope a b c d x := by
  unfold value slope
  grind

/-- When the quadratic eliminant vanishes identically the point is linear. -/
theorem triple (a b c d x : R) :
    3*(4*a*x+b)^3=48*a^2*slope a b c d x-
      12*a*(8*a*c-3*b^2)*x-b*(8*a*c-3*b^2)-4*a*(12*a*d-2*b*c) := by
  unfold slope
  grind

end Erdos132.QuarticEliminant
#print axioms Erdos132.QuarticEliminant.eliminate
#print axioms Erdos132.QuarticEliminant.triple
