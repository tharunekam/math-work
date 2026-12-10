import Mathlib

namespace Erdos552

theorem opposite_row_pointwise (r : ℤ) : r ≤ 1 + (r - 1)^2 := by
  by_cases hr : r ≤ 1
  · nlinarith [sq_nonneg (r - 1)]
  · have h2 : 2 ≤ r := by omega
    nlinarith [mul_nonneg (show 0 ≤ r - 1 by omega) (show 0 ≤ r - 2 by omega)]

theorem opposite_row_incidence_cancel (d m g T delta : ℤ)
    (hm : 0 < m) (hbudget : d*m ≤ m+delta+2*T)
    (hdelta : delta=m*(m-d)) (hcap : 4*T ≤ m*g) :
    4*d ≤ 2*m+g+2 := by
  by_contra h
  have hp : 0 < 4*d-2*m-g-2 := by omega
  have hmul := mul_pos hm hp
  nlinarith

theorem opposite_row_linear_gap (d m p g : ℤ)
    (hinc : 4*d ≤ 2*m+g+2) (hcap : g ≤ p-m+2) (hmp : m ≤ p) :
    4*d ≤ m+p+4 ∧ 2*d-2 ≤ p := by omega

theorem opposite_row_strict_support (d m T delta : ℤ)
    (hm : 4 < m) (hbudget : d*m ≤ m+delta+2*T)
    (hdelta : delta=m*(m-d)) (hcap : 4*T ≤ (m-2)^2+4) :
    4*d < 3*m := by
  by_contra h
  have hm0 : 0 ≤ m := by omega
  have hp : 3*m ≤ 4*d := by omega
  have hmul := mul_le_mul_of_nonneg_right hp hm0
  nlinarith

theorem opposite_row_even_gap (d p : ℤ)
    (hbase : 2*d-2 ≤ p) (heq : p=2*d-2 → d≤3)
    (hd : 4≤d) (hpar : ∃ k : ℤ, p=2*k) :
    2*d ≤ p := by
  obtain ⟨k,hk⟩ := hpar
  by_contra h
  have hh : p=2*d-2 := by omega
  have hd' := heq hh
  omega

theorem opposite_row_unit_count (d m p g h b a : ℤ)
    (hinc : 4*d ≤ 2*m+g+2) (hheavy : h ≤ p-m-g+4)
    (hbad : b ≤ p-m+h) (hsplit : a+b+h=m) :
    8*d-3*p-12 ≤ a := by omega

theorem opposite_row_unit_energy (d m p a : ℤ)
    (hcount : 8*d-3*p-12 ≤ a)
    (henergy : a*(d-3)^2 ≤ m*(m-d)) :
    (8*d-3*p-12)*(d-3)^2 ≤ m*(m-d) := by
  exact le_trans (mul_le_mul_of_nonneg_right hcount (sq_nonneg (d-3))) henergy

theorem opposite_row_large_gap (d m p a : ℤ)
    (hd : 54 ≤ d) (hm : d ≤ m) (hmp : m ≤ p)
    (hcount : 8*d-3*p-12 ≤ a)
    (henergy : a*(d-3)^2 ≤ m*(m-d)) :
    8*d-16 ≤ 3*p := by
  by_contra hn
  have hf : 5 ≤ a := by omega
  have hdm : 0 ≤ m-d := by omega
  have hm3 : 0 ≤ 8*d-3*m := by omega
  have hmd3 : 0 ≤ 5*d-3*(m-d) := by omega
  have hb : 9*(m*(m-d)) ≤ 40*d^2 := by
    nlinarith [mul_nonneg hm3 hdm, mul_nonneg (show 0 ≤ 8*d by omega) hmd3]
  have he := mul_le_mul_of_nonneg_right hf (sq_nonneg (d-3))
  have hs : 40*d^2 < 45*(d-3)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ d-54 by omega) (show 0 ≤ d by omega)]
  nlinarith

theorem opposite_row_completion_cycles (q p cycles : ℤ)
    (hgap : 8*(q+1)-16 ≤ 3*p) (hcap : p ≤ 20*cycles) :
    2*(q-1) ≤ 15*cycles := by omega

end Erdos552

#print axioms Erdos552.opposite_row_pointwise
#print axioms Erdos552.opposite_row_incidence_cancel
#print axioms Erdos552.opposite_row_linear_gap
#print axioms Erdos552.opposite_row_strict_support
#print axioms Erdos552.opposite_row_even_gap
#print axioms Erdos552.opposite_row_unit_count
#print axioms Erdos552.opposite_row_unit_energy
#print axioms Erdos552.opposite_row_large_gap
#print axioms Erdos552.opposite_row_completion_cycles
