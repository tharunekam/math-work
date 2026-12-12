import Mathlib

namespace Erdos552

theorem srg_residual_row_identity (a c d k l m delta : ℤ)
    (hk : 2*k=a*d+c) (hdelta : delta=k*(k-l-1)-m*d*(d-1)) :
    a*a*delta=k*(a*a*(k-l-1)-2*m*(a*d-a-c))-m*c*(c+a) := by
  have hd : a*a*d*(d-1)=(2*k)*(a*d-a-c)+c*(c+a) := by
    rw [hk]
    ring
  rw [hdelta]
  linear_combination -m*hd

theorem srg_residual_residue (a d c : ℤ) (hc : 8*c=(a-1)*(a-3)) :
    8*(a*d-a-c)=a*(8*d-4-a)-3 := by
  linear_combination -hc

theorem srg_residual_mod_nine (a d c q b : ℤ)
    (ha : a=3*q) (hd : d=3*b+2) (hc : 8*c=(a-1)*(a-3)) :
    ∃ z : ℤ, 8*(a*d-a-c)=9*z-3 := by
  refine ⟨q*(8*b+4-q), ?_⟩
  rw [ha] at hc ⊢
  rw [hd]
  linear_combination -hc

theorem srg_residual_nonzero_bezout (a t m u v w : ℤ)
    (hm : 0 < m) (hsmall : 3 * m < a * a)
    (hb : 2*t*u+a*a*v=3) :
    a*a*w-2*m*t ≠ 0 := by
  intro he
  have hh : 3*m=a*a*(w*u+m*v) := by
    linear_combination -m*hb-u*he
  have hp : 0 < w*u+m*v := by
    by_contra! hn
    have hnp := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hn
    nlinarith only [hh,hm,hnp]
  have hp1 : 1 ≤ w*u+m*v := by omega
  have hmul := mul_le_mul_of_nonneg_left hp1 (sq_nonneg a)
  nlinarith only [hmul,hh,hsmall]

theorem srg_residual_integer_gap (k z e delta a : ℤ)
    (hk : 0 ≤ k) (hz : z ≠ 0) (he : 2*|e| ≤ k)
    (h : a*a*delta=k*z-e) : k ≤ 2*|a*a*delta| := by
  have hza : 1 ≤ |z| := by
    have hp : 0 < |z| := abs_pos.mpr hz
    omega
  have htri : |k*z| ≤ |a*a*delta|+|e| := by
    have hh : k*z=a*a*delta+e := by linarith
    rw [hh]
    exact abs_add_le _ _
  rw [abs_mul, abs_of_nonneg hk] at htri
  have hmul := mul_le_mul_of_nonneg_left hza hk
  nlinarith only [htri,hmul,he]

theorem srg_residual_irregular_row (k n t s l m : ℤ) :
    (k-t)*(k-1)-s-l*(k-t)-m*(n-1-(k-t)) =
      (k*(k-l-1)-m*(n-1-k))-(k-1-l+m)*t-s := by
  ring

theorem srg_residual_odd_matching (n h surplus i : ℤ)
    (hs : (2 : ℤ) * h ≤ surplus) (hi : n - 2*h - surplus ≤ 2*i) :
    n - 2*surplus ≤ 2*i := by
  omega

end Erdos552

#print axioms Erdos552.srg_residual_row_identity
#print axioms Erdos552.srg_residual_residue
#print axioms Erdos552.srg_residual_mod_nine
#print axioms Erdos552.srg_residual_nonzero_bezout
#print axioms Erdos552.srg_residual_integer_gap
#print axioms Erdos552.srg_residual_irregular_row
#print axioms Erdos552.srg_residual_odd_matching
