import Init

namespace Erdos132.TerminalCirclePolynomial
open Lean.Grind
universe uR
variable {R : Type uR} [CommRing R]

def circle (u v w : R) : R :=
  2*(u*v+v*w+w*u)-u^2-v^2-w^2-u*v*w

/-- Gram determinant of three points at equal squared distance t from
one center. The normalized pairwise squared chords are u,v,w. -/
theorem gram (t u v w : R) :
    (2*t)*(2*t)*(2*t)+2*(2*t-t*u)*(2*t-t*v)*(2*t-t*w)
      -(2*t)*(2*t-t*u)^2-(2*t)*(2*t-t*v)^2-(2*t)*(2*t-t*w)^2 =
    2*t^3*circle u v w := by
  unfold circle
  grind

theorem one_other (a b c x : R) :
    circle (a*x) b c =
    -(a^2)*x^2+(2*a*(b+c)-a*b*c)*x-(b-c)^2 := by
  unfold circle
  grind

theorem two_other (a b c x : R) :
    circle (a*x) (b*x) c =
    (-(a-b)^2-a*b*c)*x^2+2*(a+b)*c*x-c^2 := by
  unfold circle
  grind

theorem three_other (a b c x : R) :
    circle (a*x) (b*x) (c*x) =
    x^2*(2*(a*b+b*c+c*a)-a^2-b^2-c^2-x*a*b*c) := by
  unfold circle
  grind

end Erdos132.TerminalCirclePolynomial

#print axioms Erdos132.TerminalCirclePolynomial.gram
#print axioms Erdos132.TerminalCirclePolynomial.one_other
#print axioms Erdos132.TerminalCirclePolynomial.two_other
#print axioms Erdos132.TerminalCirclePolynomial.three_other
