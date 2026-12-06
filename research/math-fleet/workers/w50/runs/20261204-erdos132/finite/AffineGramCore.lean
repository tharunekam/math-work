import Init

namespace Erdos132.AffineGramCore

open Lean.Grind

variable {R : Type} [CommRing R]

theorem frame_norm (p q x y : R) :
    (p*x+q*y)^2+(q*x-p*y)^2=(p^2+q^2)*(x^2+y^2) := by grind

theorem root_identity (a b c r : R) (root : r^2=(c-a)^2+b^2) :
    ((c-a)+r)^2-b^2-2*((c-a)+r)*(c-a)=0 := by grind

theorem first_axis (a b c k x y : R) (eigen : k^2-b^2-2*k*(c-a)=0) :
    (b*x+k*y)^2=(b^2-2*k*a)*(x^2+y^2)+2*k*(a*x^2+b*x*y+c*y^2) := by grind

theorem tracefree (a b c x y u v : R) (energy : x^2+y^2=u^2+v^2)
    (same : a*x^2+b*x*y+c*y^2=a*u^2+b*u*v+c*v^2) :
    (a-c)*(x^2-u^2)+b*(x*y-u*v)=0 := by grind

theorem two_rows (a b c p q u v : R) (first : (a-c)*p+b*q=0) (second : (a-c)*u+b*v=0) :
    (a-c)*(p*v-q*u)=0 ∧ b*(p*v-q*u)=0 := by grind

end Erdos132.AffineGramCore

#print axioms Erdos132.AffineGramCore.frame_norm
#print axioms Erdos132.AffineGramCore.root_identity
#print axioms Erdos132.AffineGramCore.first_axis
#print axioms Erdos132.AffineGramCore.tracefree
#print axioms Erdos132.AffineGramCore.two_rows
