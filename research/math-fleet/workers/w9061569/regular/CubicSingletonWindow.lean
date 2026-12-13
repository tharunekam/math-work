import Mathlib

namespace Erdos552

theorem cubic_singleton_window_transform (h C V X ell : ℝ) :
    let W := V+4*ell
    let Y := X+2*ell*h
    (2*W*h^2+4*(h+C)*X+(-2*C^3+2*C*W)*h-C^4/2+C^2*W+W^2/2)
      -2*ell*W+4*ell^2 =
    2*V*h^2+4*(h+C)*Y+(-2*C^3+2*C*V)*h-C^4/2+C^2*V+V^2/2+
      (4*C^2+2*V)*ell+4*ell^2 := by
  dsimp
  ring

theorem cubic_singleton_window_trace_range (u v : ℝ)
    (hu : 0 ≤ u) (hv : u ≤ 1/16) (he1 : -1/4 < v) (he2 : v < 1/4) :
    -1 < -8*u+v ∧ -8*u+v < 1 := by
  constructor <;> linarith

theorem cubic_singleton_window_zero_range (u v : ℝ)
    (hu : 0 ≤ u) (hv : u ≤ 1/16) (he1 : -1/4 < v) (he2 : v < 1/4) :
    -1 < -2*u+v ∧ -2*u+v < 1 := by
  constructor <;> linarith

theorem cubic_singleton_window_trace_integer (h Y ell : ℤ)
    (hlo : -1 < 8*Y-20*h+4*ell-5)
    (hhi : 8*Y-20*h+4*ell-5 < 1) : False := by
  omega

theorem cubic_singleton_window_zero_integer (h Y V : ℤ)
    (hlo : -1 < 2*Y+(1+2*V)*h)
    (hhi : 2*Y+(1+2*V)*h < 1) :
    2*Y+(1+2*V)*h=0 := by
  omega

theorem cubic_singleton_window_odd (h Y V : ℤ)
    (hodd : h % 2 = 1) (hv : V = -4 ∨ V = -2) :
    2*Y+(1+2*V)*h ≠ 0 := by
  rcases hv with hv | hv <;> subst V <;> omega

theorem cubic_singleton_window_growth (ell V : ℝ) (hv : V = -4 ∨ V = -2) :
    2*ell^2-25 ≤ 4*ell^2+(2+4*V)*ell+V^2/2 := by
  rcases hv with hv | hv
  · rw [hv]
    nlinarith [sq_nonneg (ell-7/2)]
  · rw [hv]
    nlinarith [sq_nonneg (ell-3/2)]

end Erdos552

#print axioms Erdos552.cubic_singleton_window_transform
#print axioms Erdos552.cubic_singleton_window_trace_range
#print axioms Erdos552.cubic_singleton_window_zero_range
#print axioms Erdos552.cubic_singleton_window_trace_integer
#print axioms Erdos552.cubic_singleton_window_zero_integer
#print axioms Erdos552.cubic_singleton_window_odd
#print axioms Erdos552.cubic_singleton_window_growth
