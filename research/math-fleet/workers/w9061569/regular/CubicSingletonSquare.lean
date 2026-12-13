import Mathlib

namespace Erdos552

theorem cubic_singleton_square_mod_two (a : ℤ) : ∃ k : ℤ, a^2-a=2*k := by
  have h : ∃ b : ℤ, a=2*b ∨ a=2*b+1 := ⟨a/2, by omega⟩
  rcases h with ⟨b,h | h⟩
  · refine ⟨2*b^2-b, ?_⟩
    rw [h]
    ring
  · refine ⟨2*b^2+b, ?_⟩
    rw [h]
    ring

theorem cubic_singleton_mod_two (t e d p W V C : ℤ)
    (hW : W=t^2-2*p) (hV : V=W+e^2-4*d) (hC : C=t+e) :
    ∃ k : ℤ, V-C=2*k := by
  obtain ⟨x,hx⟩ := cubic_singleton_square_mod_two t
  obtain ⟨y,hy⟩ := cubic_singleton_square_mod_two e
  refine ⟨x+y-p-2*d, ?_⟩
  linarith

theorem cubic_singleton_alpha_odd (j : ℤ) (α : ℝ)
    (ha : 0 ≤ α) (hb : α ≤ 1/2) (h : 4*α=-1+2*(j : ℝ)) :
    α=1/4 := by
  have hlo : (0:ℝ) ≤ -1+2*(j:ℝ) := by linarith
  have hhi : -1+2*(j:ℝ) ≤ 2 := by linarith
  have hlo' : (0:ℤ) ≤ -1+2*j := by exact_mod_cast hlo
  have hhi' : -1+2*j ≤ 2 := by exact_mod_cast hhi
  have hj : j=1 := by omega
  rw [hj] at h
  norm_num at h
  linarith

theorem cubic_singleton_alpha_even (j : ℤ) (α : ℝ)
    (ha : 0 ≤ α) (hb : α ≤ 1/2) (h : 4*α=2*(j : ℝ)) :
    α=0 ∨ α=1/2 := by
  have hlo : (0:ℝ) ≤ 2*(j:ℝ) := by linarith
  have hhi : 2*(j:ℝ) ≤ 2 := by linarith
  have hlo' : (0:ℤ) ≤ 2*j := by exact_mod_cast hlo
  have hhi' : 2*j ≤ 2 := by exact_mod_cast hhi
  have hj : j=0 ∨ j=1 := by omega
  rcases hj with hj | hj
  · left
    rw [hj] at h
    norm_num at h
    linarith
  · right
    rw [hj] at h
    norm_num at h
    linarith

theorem cubic_singleton_newton_residual (h C V X : ℝ) :
    let t := h+C
    let W := 3*h^2+V
    let p := (t^2-W)/2
    let q := -h^3+X
    t^4-4*t^2*p+2*p^2+4*t*q-2*h^2*W+3*h^4 =
      2*V*h^2+4*(h+C)*X+(-2*C^3+2*C*V)*h-C^4/2+C^2*V+V^2/2 := by
  dsimp
  ring

theorem cubic_singleton_trace_coefficient (C V : ℝ) :
    (6-8*(1+V/4))*C/4+V*C/2=-C/2 := by ring

theorem cubic_singleton_odd_trace_rounding (h X : ℤ)
    (hlo : -1 < 8*X-20*h-5) (hhi : 8*X-20*h-5 < 1) : False := by omega

theorem cubic_singleton_odd_square_rounding (h X V : ℤ)
    (hodd : h%2=1) (hv : V=-4 ∨ V=-2)
    (hEq : 2*X=(-1-2*V)*h) : False := by
  rcases hv with hv | hv <;> subst V <;> norm_num at hEq <;> omega

theorem cubic_singleton_even_energy_coeff (α b η V : ℝ)
    (hV : V=4*(α-1))
    (hE : η+7/2-2*α-2*α^2-2*b^2 =
      (6-8*α)/8+V^2/8+(b^2-1)^2) :
    b^4=η-1/4+3*α-4*α^2 := by
  rw [hV] at hE
  nlinarith

theorem cubic_singleton_even_energy_no_integer (q η : ℤ)
    (h : 4*q=4*η-1 ∨ 4*q=4*η+1) : False := by omega

end Erdos552

#print axioms Erdos552.cubic_singleton_square_mod_two
#print axioms Erdos552.cubic_singleton_mod_two
#print axioms Erdos552.cubic_singleton_alpha_odd
#print axioms Erdos552.cubic_singleton_alpha_even
#print axioms Erdos552.cubic_singleton_newton_residual
#print axioms Erdos552.cubic_singleton_trace_coefficient
#print axioms Erdos552.cubic_singleton_odd_trace_rounding
#print axioms Erdos552.cubic_singleton_odd_square_rounding
#print axioms Erdos552.cubic_singleton_even_energy_coeff
#print axioms Erdos552.cubic_singleton_even_energy_no_integer
