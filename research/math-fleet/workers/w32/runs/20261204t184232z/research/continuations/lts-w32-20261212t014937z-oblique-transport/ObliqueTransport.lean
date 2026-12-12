import FormalConjectures.ErdosProblems.«661»

namespace Fleet661ScopedObliqueTransport

/-- The base equality survives all shared shifts along the perpendicular. -/
theorem transportedNorm (u v w t : ℝ) (h : w*(u-v)=2*u*v) :
    (u+v+t*(u-v))^2+(w+t*(u+v))^2 =
    (t*(u-v))^2+(u-v+w+t*(u+v))^2 := by
  linear_combination -2*h

/-- Equal norms and projections give exact norm transport. -/
theorem equalNormProjection (x y a b c d t : ℝ)
    (hn : x^2+y^2=a^2+b^2) (hp : x*c+y*d=a*c+b*d) :
    (x+t*c)^2+(y+t*d)^2=(a+t*c)^2+(b+t*d)^2 := by
  linear_combination hn + 2*t*hp

/-- The only possible collision along one line, aside from equality. -/
theorem scalarCollision (x y c d s t : ℝ)
    (h : (x+s*c)^2+(y+s*d)^2=(x+t*c)^2+(y+t*d)^2) :
    s=t ∨ (s+t)*(c^2+d^2)=-2*(x*c+y*d) := by
  have hf : (s-t)*((s+t)*(c^2+d^2)+2*(x*c+y*d))=0 := by
    linear_combination h
  rcases mul_eq_zero.mp hf with hst | hst
  · left
    linarith
  · right
    linarith

/-- Rational-rotation comparison preserves the shared row length. -/
theorem rotatedLength (a b : ℤ) :
    (3*a-4*b)^2+(4*a+3*b)^2=(5*a)^2+(5*b)^2 := by
  ring

end Fleet661ScopedObliqueTransport
