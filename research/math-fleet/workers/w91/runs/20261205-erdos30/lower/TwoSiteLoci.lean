import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra of the two marked neighbors of a quadratic Bose arc.
The normalized phase and its conjugate are u and v. -/

namespace W91.TwoSiteLoci

variable {K : Type*} [Field K]

theorem endpoint_denominators {x y : K} (hs : y^2 ≠ x^2) :
    y^2-x^2 ≠ 0 ∧ x+y ≠ 0 := by
  refine ⟨sub_ne_zero.mpr hs, ?_⟩
  intro h
  apply hs
  linear_combination (y-x)*h

theorem forced_phase {x y u v : K} (hs : y^2 ≠ x^2) (h0 : u+v=1)
    (h1 : y^2*u+x^2*v=1) :
    x*u=x*(1-x^2)/(y^2-x^2) := by
  apply (eq_div_iff (endpoint_denominators hs).1).mpr
  linear_combination x*h1-x^3*h0

theorem zero_site_trace {x y u v : K} (hs : y^2 ≠ x^2) (h0 : u+v=1)
    (h1 : y^2*u+x^2*v=1) :
    x*u+y*v=((x+y)^2-x*y-1)/(x+y) := by
  apply (eq_div_iff (endpoint_denominators hs).2).mpr
  linear_combination ((x+y)^2-x*y)*h0-h1

theorem conic_interior_hit {x y u v : K} (h0 : u+v=1) (h1 : y^2*u+x^2*v=1)
    (hcon : x^2+y^2=2) : x^2*u+y^2*v=1 := by
  linear_combination (x^2+y^2)*h0-h1+hcon

theorem binary_line_interior_hit {x y u v : K} (htwo : (2 : K)=0)
    (hs : y^2 ≠ x^2) (h0 : u+v=1) (h1 : y^2*u+x^2*v=1)
    (hn : x*y=(x+y)^2+(x+y)+1) : x*u+y*v=1 := by
  rw [zero_site_trace hs h0 h1]
  apply (div_eq_iff (endpoint_denominators hs).2).mpr
  linear_combination -hn-(x+y+1)*htwo

private theorem fifth_site_polynomial {x y u v : K} (h0 : u+v=1)
    (h1 : y^2*u+x^2*v=1) :
    x^6*u+y^6*v =
      (x^2+y^2)^3-(x^2+y^2)^2-2*(x^2+y^2)*(x^2*y^2)+x^2*y^2 := by
  linear_combination ((x^2+y^2)^3-2*(x^2+y^2)*(x^2*y^2))*h0 -
    ((x^2+y^2)^2-x^2*y^2)*h1

theorem binary_fifth_site_trace {x y u v : K} (htwo : (2 : K)=0)
    (h0 : u+v=1) (h1 : y^2*u+x^2*v=1) :
    x^6*u+y^6*v=((x+y)^3+(x+y)^2+x*y)^2 := by
  have sqadd (a b : K) : (a+b)^2=a^2+b^2 := by linear_combination (a*b)*htwo
  calc
    _ = _ := fifth_site_polynomial h0 h1
    _ = (x^2+y^2)^3+(x^2+y^2)^2+x^2*y^2 := by
      linear_combination -((x^2+y^2)^2+(x^2+y^2)*(x^2*y^2))*htwo
    _ = ((x+y)^2)^3+((x+y)^2)^2+(x*y)^2 := by rw [sqadd x y]; ring
    _ = _ := by rw [sqadd ((x+y)^3+(x+y)^2) (x*y), sqadd ((x+y)^3) ((x+y)^2)]; ring

theorem binary_cubic_interior_hit {x y u v : K} (htwo : (2 : K)=0)
    (h0 : u+v=1) (h1 : y^2*u+x^2*v=1) (hn : x*y=(x+y)^3+(x+y)^2+1) :
    x^6*u+y^6*v=1 := by
  have h : (x+y)^3+(x+y)^2+x*y=1 := by
    linear_combination hn+((x+y)^3+(x+y)^2)*htwo
  rw [binary_fifth_site_trace htwo h0 h1, h, one_pow]

/-- The Artin–Schreier relation after clearing the single denominator t. -/
theorem artin_schreier_norm {t w b : K} (htwo : (2 : K)=0)
    (h : t*(w^2+w)=t^2+1+t*(1+(b^2+b))) :
    (t*(w+b)+1)*(t*(w+b)+1+t)=t^3+t^2+1 := by
  linear_combination t*h+(t^2*w*b+t*(w+b)+t^2*(b^2+b)+t)*htwo

end W91.TwoSiteLoci
