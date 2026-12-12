import Mathlib

namespace Fleet661CommonBisectors

/-- A clean split-prime denominator with zero pairing forces the normal
    to be isotropic; this field lemma is the local algebraic step. -/
theorem normal_isotropic {F : Type*} [Field F]
    (ax ay ux uy : F) (ha : ax ≠ 0)
    (hn : ax ^ 2 + ay ^ 2 = 0)
    (hr : ux * ax - uy * ay = 0) :
    ux ^ 2 + uy ^ 2 = 0 := by
  have h : ax ^ 2 * (ux ^ 2 + uy ^ 2) = 0 := by
    linear_combination (ux * ax + uy * ay) * hr + uy ^ 2 * hn
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha)

/-- Completion of squares for the reciprocal pin circle. -/
theorem line_circle (x y ux uy : ℚ) :
    (2*x-ux)^2 + (2*y+uy)^2 - (ux^2+uy^2) =
      4*(x^2+y^2-(ux*x-uy*y)) := by ring

/-- A secant parallel to the normal with midpoint on the pin line
    gives equal actual squared distances. -/
theorem midpoint_equal_distance (nx ny t px py bx by cx cy k : ℝ)
    (hp : nx*px+ny*py=t)
    (hx : cx=bx+k*nx) (hy : cy=by+k*ny)
    (hm : nx*(bx+cx)+ny*(by+cy)=2*t) :
    (cx-px)^2+(cy-py)^2=(bx-px)^2+(by-py)^2 := by
  subst cx
  subst cy
  linear_combination k*hm - 2*k*hp

/-- Factorization underlying the reflected reciprocal pair. -/
theorem reflection_factorization (a b u v : ℚ) :
    (2*a+u)*(2*b+v)-u*v = 2*(2*a*b+a*v+b*u) := by ring

end Fleet661CommonBisectors
