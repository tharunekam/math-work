import Mathlib

namespace W9061577.RatioExceptionalCurve

theorem cover (D w q : ℚ) (h : w^3+(1-3*w)*q-D*q^2=0) :
    (D^2*q)^2+3*(D*w)*(D^2*q)-D*(D^2*q)=(D*w)^3 := by
  linear_combination -D^3*h

theorem spread (D u v : ℚ) (h : u+v ≠ 0) :
    4*(D^2*((u^3+v^3)/(u+v)^3))-D^2=3*(D*(u-v)/(u+v))^2 := by
  field_simp [h] <;> ring

theorem quartic (D X Y S : ℚ)
    (h : Y^2+3*X*Y-D*Y=X^3) (hs : 3*S^2=4*Y-D^2) :
    16*X^3=(D^2+3*S^2)*(D^2+3*S^2+12*X-4*D) := by
  have hy : D^2+3*S^2=4*Y := by linarith
  rw [hy]
  linear_combination -16*h

theorem branch (D : ℚ) :
    4*(D^2/4)-(D^2/4-D)^2=D^3*(8-D)/16 := by ring

theorem duplication_content (a b d : ℤ) :
    4*(a^3+2*d*b^3)-(4*a^3-d*b^3)=9*d*b^3 := by ring

end W9061577.RatioExceptionalCurve
