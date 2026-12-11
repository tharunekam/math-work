import Mathlib

namespace Erdos552

/-- A vertex in a size-d leave clique at order d^2+1 has degree d. -/
theorem one_hole_clique_degree (d g : ℤ) (hd : 3 ≤ d) (hg : d ≤ g)
    (h : g*(d-1) ≤ d*d-(d-1)) : g = d := by
  by_contra hn
  have hgd : d+1 ≤ g := by omega
  have hp := mul_nonneg (sub_nonneg.mpr hgd) (show 0 ≤ d-1 by omega)
  nlinarith only [hp,h,hd]

/-- The commutation polynomial at the single uncovered vertex forces
the original and leave neighborhoods to coincide. -/
theorem one_hole_overlap_rigidity (d b c : ℤ) (hd : 4 ≤ d) (hb : 0 ≤ b)
    (hc : c = d-b) (hledger : c = b*(d-b)+(d-b)*(d-2)) : b = d := by
  have hz : (d-b)*(d+b-3) = 0 := by nlinarith only [hc,hledger]
  rcases mul_eq_zero.mp hz with h | h <;> linarith

/-- The two-dimensional quotient is spectrally disjoint from the
three-dimensional standard block for d > 2. -/
theorem one_hole_quotient_remainder (d x : ℤ) (h : x*x+x+1=d) :
    (x+1)^3-d*(x+1)^2+1=d*(2-d) := by
  rw [← h]
  ring

/-- All signed square roots on the standard cubic block have trace zero
over the rationals, by the factorization into trace-zero cubics. -/
theorem one_hole_cubic_factor (d x : ℤ) :
    x^2*(d-x^2)^2-1=(x^3-d*x-1)*(x^3-d*x+1) := by
  ring

/-- The d+1 square eigenspace alone cannot cancel the forced quotient trace. -/
theorem one_hole_plus_square_trace (d s m : ℤ) (hs : 3 ≤ s)
    (hd : d=s*s-1) (ht : d-1+m*s=0) : False := by
  have hp : (s+m)*s=2 := by nlinarith only [hd,ht]
  by_cases h : s+m ≤ 0
  · have hprod := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ s by omega)
    linarith
  · have h1 : 1 ≤ s+m := by omega
    have hprod := mul_le_mul_of_nonneg_right h1 (show 0 ≤ s by omega)
    nlinarith only [hprod,hp,hs]

/-- An even square root of d-1 is incompatible with the sign multiplicity
parity of the symmetric zero-row-sum tail. -/
theorem one_hole_even_root_parity (d s r n m k : ℤ)
    (hs : s=2*r) (hd : d=s*s+1) (hn : 2*n=d*(d-3))
    (hm : m= -s) (hpar : n-m=2*k) : False := by
  have hde : d=4*r^2+1 := by rw [hs] at hd; nlinarith only [hd]
  have he : (4*r^2+1)*((4*r^2+1)-3)=2*(2*(4*r^4-r^2-1)+1) := by ring
  rw [hde] at hn
  have hf : n=2*(4*r^4-r^2-1)+1 := by linarith only [he,hn]
  omega

end Erdos552

#print axioms Erdos552.one_hole_clique_degree
#print axioms Erdos552.one_hole_overlap_rigidity
#print axioms Erdos552.one_hole_quotient_remainder
#print axioms Erdos552.one_hole_cubic_factor
#print axioms Erdos552.one_hole_plus_square_trace
#print axioms Erdos552.one_hole_even_root_parity
