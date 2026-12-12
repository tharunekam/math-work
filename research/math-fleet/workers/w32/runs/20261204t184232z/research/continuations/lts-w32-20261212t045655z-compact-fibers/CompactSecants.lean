import Mathlib

namespace Fleet661ScopedCompactSecants

/-- The cancellation factor is the full length multiplier, not just the modulus. -/
theorem secantIdentity (r a b x y g u v : ℤ) :
    (a+r*(x+g*u))^2+(b+r*(y+g*v))^2-
      ((a+r*x)^2+(b+r*y)^2) =
      r*g*(2*(a*u+b*v)+r*(2*(x*u+y*v)+g*(u^2+v^2))) := by
  ring

/-- An equal norm secant forces the primitive-direction dot-product condition. -/
theorem secantDividesTwiceDot (r a b x y g u v : ℤ)
    (hr : r ≠ 0) (hg : g ≠ 0)
    (h : (a+r*(x+g*u))^2+(b+r*(y+g*v))^2 =
      (a+r*x)^2+(b+r*y)^2) : r ∣ 2*(a*u+b*v) := by
  have he : r*g*(2*(a*u+b*v)+r*(2*(x*u+y*v)+g*(u^2+v^2))) = 0 := by
    rw [← secantIdentity, h, sub_self]
  have hh := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hr hg)
  refine ⟨-(2*(x*u+y*v)+g*(u^2+v^2)), ?_⟩
  linear_combination hh

/-- A Bezout certificate for oddness removes the factor two. -/
theorem secantDotFromBezout (r z s t : ℤ)
    (hbez : 2*s+r*t = 1) (h : r ∣ 2*z) : r ∣ z := by
  obtain ⟨w,hw⟩ := h
  refine ⟨s*w+t*z, ?_⟩
  calc
    z = (2*s+r*t)*z := by rw [hbez, one_mul]
    _ = s*(2*z)+r*t*z := by ring
    _ = r*(s*w+t*z) := by rw [hw]; ring

/-- A common circle has at most two parameters on any nonconstant line. -/
theorem lineParameterCollision (x y u v s t : ℝ)
    (h : (x+s*u)^2+(y+s*v)^2=(x+t*u)^2+(y+t*v)^2)
    (hst : s ≠ t) : (s+t)*(u^2+v^2) = -2*(x*u+y*v) := by
  have hf : (s-t)*((s+t)*(u^2+v^2)+2*(x*u+y*v)) = 0 := by
    linear_combination h
  have hh := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hst)
  linear_combination hh

/-- Determinant divisibility from two linear congruence certificates and Bezout. -/
theorem detDivides (r a b u v x y s t w : ℤ)
    (hbez : s*a+t*b+r*w=1)
    (h1 : r ∣ a*u+b*v) (h2 : r ∣ a*x+b*y) : r ∣ u*y-v*x := by
  obtain ⟨j,hj⟩ := h1
  obtain ⟨k,hk⟩ := h2
  refine ⟨s*(j*y-k*v)+t*(u*k-x*j)+w*(u*y-v*x), ?_⟩
  calc
    u*y-v*x = (s*a+t*b+r*w)*(u*y-v*x) := by rw [hbez, one_mul]
    _ = s*((a*u+b*v)*y-(a*x+b*y)*v)+
        t*(u*(a*x+b*y)-x*(a*u+b*v))+r*w*(u*y-v*x) := by ring
    _ = r*(s*(j*y-k*v)+t*(u*k-x*j)+w*(u*y-v*x)) := by rw [hj,hk]; ring

end Fleet661ScopedCompactSecants
