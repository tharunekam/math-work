import Mathlib

namespace Erdos661BiaxialResearch

theorem primitive_secant_cancel (x y u v T g : ℤ)
    (hT : T ≠ 0) (hg : g ≠ 0)
    (h : (x + T*g*u)^2 + (y + T*g*v)^2 = x^2 + y^2) :
    2*(x*u+y*v) + T*g*(u^2+v^2) = 0 := by
  have he : (T*g)*(2*(x*u+y*v) + T*g*(u^2+v^2)) = 0 := by
    calc
      _ = (x + T*g*u)^2 + (y + T*g*v)^2 - (x^2 + y^2) := by ring
      _ = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hT hg)

theorem cancel_two_with_bezout (T d k a b : ℤ)
    (hab : a*T+b*2=1) (hk : 2*d=T*k) : T ∣ d := by
  refine ⟨a*d+b*k, ?_⟩
  calc
    d = (a*T+b*2)*d := by rw [hab]; ring
    _ = a*T*d+b*(2*d) := by ring
    _ = T*(a*d+b*k) := by rw [hk]; ring

theorem equal_norm_transported_pair (x y u v j : ℤ)
    (h : x*u+y*v=0) :
    (x+j*u)^2+(y+j*v)^2=(x-j*u)^2+(y-j*v)^2 := by
  calc
    _ = (x-j*u)^2+(y-j*v)^2+4*j*(x*u+y*v) := by ring
    _ = _ := by rw [h]; ring

end Erdos661BiaxialResearch
