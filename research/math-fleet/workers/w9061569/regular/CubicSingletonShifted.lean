import Mathlib

namespace Erdos552

theorem cubic_singleton_shifted_residual (V ell : ℝ) :
    (2+2*V)*ell+(V+4*ell)^2/2-2*ell*(V+4*ell)+3*ell^2 =
      V^2/2+(2+4*V)*ell+3*ell^2 := by ring

theorem cubic_singleton_shifted_trace_coefficient (C V ell : ℝ) :
    (6-8*(1+V/4))*C/4+(V+4*ell)*C/2 = -C/2+2*C*ell := by ring

theorem cubic_singleton_shifted_trace_rounding (h X ell : ℤ)
    (hlo : -1 < 8*X-20*h+16*(ell*h)-5+4*ell)
    (hhi : 8*X-20*h+16*(ell*h)-5+4*ell < 1) : False := by omega

theorem cubic_singleton_shifted_odd_square_rounding (h X V ell : ℤ)
    (hodd : h%2=1) (hv : V=-4 ∨ V=-2)
    (hEq : 2*X=(-1-2*V)*h-4*(ell*h)) : False := by
  rcases hv with hv | hv <;> subst V <;> norm_num at hEq <;> omega

theorem cubic_singleton_shifted_even_coeff (α b x V ell : ℝ)
    (hV : V=4*(α-1))
    (hE : x+7/2-2*α-2*α^2-2*b^2 =
      (6-8*α)/8+V^2/8+(V+1/2)*ell+ell^2+(b^2-1)^2) :
    b^4=x-1/4+3*α-4*α^2-(V+1/2)*ell-ell^2 := by
  rw [hV] at hE ⊢
  nlinarith

theorem cubic_singleton_shifted_parity (ell eps : ℤ) (h : eps=ell%2) :
    ∃ k : ℤ, ell+eps=2*k := by
  refine ⟨ell/2+eps, ?_⟩
  omega

theorem cubic_singleton_shifted_even_no_integer (q eta V ell eps : ℤ)
    (hp : ∃ k : ℤ, ell+eps=2*k)
    (h : 4*q=4*eta-2*(ell+eps)-4*(V*ell)-4*ell^2-1 ∨
         4*q=4*eta-2*(ell+eps)-4*(V*ell)-4*ell^2+1) : False := by
  obtain ⟨k,hk⟩ := hp
  omega

end Erdos552

#print axioms Erdos552.cubic_singleton_shifted_residual
#print axioms Erdos552.cubic_singleton_shifted_trace_coefficient
#print axioms Erdos552.cubic_singleton_shifted_trace_rounding
#print axioms Erdos552.cubic_singleton_shifted_odd_square_rounding
#print axioms Erdos552.cubic_singleton_shifted_even_coeff
#print axioms Erdos552.cubic_singleton_shifted_parity
#print axioms Erdos552.cubic_singleton_shifted_even_no_integer
