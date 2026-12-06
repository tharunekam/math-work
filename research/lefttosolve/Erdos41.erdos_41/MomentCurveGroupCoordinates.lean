module
prelude
public import Init
public import Init.Grind.Ring.Field
@[expose] public section

namespace Erdos41.MomentCurveGroupCoordinates

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
universe u
variable {K : Type u} [Field K]

/-- Clearing the norm-one or split-torus denominators in the positive-site law. -/
theorem torus (a b c r s : K) :
    s*(a-r)*(b-r)*(c-r) - r*(a-s)*(b-s)*(c-s) =
    (s-r)*(a*b*c-r*s*(a+b+c)+r*s*(r+s)) := by grind

/-- Clearing the three denominators in the degenerate additive chart. -/
theorem additive (a b c r : K) :
    (a-r)*(b-r)*(c-r) + r*((a-r)*(b-r)+(a-r)*(c-r)+(b-r)*(c-r)) =
    a*b*c-r^2*(a+b+c)+2*r^3 := by grind

def den (a b u : K) := a^2-a*b-u
def num (a b u v : K) := a*(den a b u)+u*b+v
def determinant (a u v : K) := u*a^2+v*a-u^2

/-- The matrix of the negative mate squares to minus its determinant. -/
theorem mixed_involution (a b u v : K) :
    (a^2-u)*den a b u-a*num a b u v = -determinant a u v ∧
    (u-a^2)*num a b u v+(a^3-a*u+v)*den a b u = -determinant a u v*b := by
  simp only [den,num,determinant]
  constructor <;> grind

theorem mixed_symmetry (a b c u v : K) (h : c*den a b u=num a b u v) :
    b*den a c u=num a c u v := by
  simp only [num,den] at *
  grind

/-- Raw, untranslated moment coordinates for arbitrary outsiders. -/
theorem positive_cubic (a e f b c h u v : K)
    (first : a+e+f=h+b+c)
    (second : a*e+a*f+e*f=u+h*(b+c)+b*c)
    (third : a*e*f=v+u*(b+c)+h*b*c) :
    a*e*f=h*(a*e+a*f+e*f)+(u-h^2)*(a+e+f)+(h^3-2*h*u+v) := by grind

/-- Linear equation for the remaining positive parameter after choosing a and e. -/
theorem positive_mate (a e f h u v : K)
    (hpos : a*e*f=h*(a*e+a*f+e*f)+(u-h^2)*(a+e+f)+(h^3-2*h*u+v)) :
    (a*e-h*(a+e)-(u-h^2))*f=h*a*e+(u-h^2)*(a+e)+(h^3-2*h*u+v) := by grind

/-- Rational two-old parametrization after clearing the exceptional denominator. -/
theorem two_old (a z f t : K) (hf : f*(1+z) = -a*z)
    (ht : a^3*z^2 = -t*(1+z)) :
    a*(a*z)+a*f+(a*z)*f=0 ∧ (a*(a*z)*f-t)*(1+z)=0 := by
  constructor <;> grind

end Erdos41.MomentCurveGroupCoordinates
#print axioms Erdos41.MomentCurveGroupCoordinates.torus
#print axioms Erdos41.MomentCurveGroupCoordinates.additive
#print axioms Erdos41.MomentCurveGroupCoordinates.mixed_involution
#print axioms Erdos41.MomentCurveGroupCoordinates.mixed_symmetry
#print axioms Erdos41.MomentCurveGroupCoordinates.positive_cubic
#print axioms Erdos41.MomentCurveGroupCoordinates.positive_mate
#print axioms Erdos41.MomentCurveGroupCoordinates.two_old
