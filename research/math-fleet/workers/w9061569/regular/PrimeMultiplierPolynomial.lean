import Mathlib

namespace Erdos552

/-- The balanced minimum for a list in which no nonnegative integer may
occur more than d times. The final incomplete block contributes the
nonnegative remainder r*(d-r). -/
theorem multiplier_multiplicity_budget (p d q r : ℤ)
    (hp : p=d*q+r) (hr : 0≤r) (hrd : r≤d) :
    p*(p-d)≤d*(d*q*(q-1)+2*r*q) := by
  have hnon : 0 ≤ r*(d-r) := mul_nonneg hr (sub_nonneg.mpr hrd)
  rw [hp]
  calc
    (d*q+r)*(d*q+r-d) =
        d*(d*q*(q-1)+2*r*q)-r*(d-r) := by ring
    _ ≤ d*(d*q*(q-1)+2*r*q) := by linarith

/-- A nonconstant line-count polynomial of degree d has at most d
preimages per value. The exact sorted-count budget forces p≤d(2k+1). -/
theorem multiplier_multiplicity_mean (p d q r k : ℤ)
    (hp0 : 0<p) (hd : 0<d)
    (hp : p=d*q+r) (hr : 0≤r) (hrd : r≤d)
    (hs : d*q*(q-1)+2*r*q≤2*p*k) :
    p≤d*(2*k+1) := by
  have hb := multiplier_multiplicity_budget p d q r hp hr hrd
  have hm := mul_le_mul_of_nonneg_left hs (le_of_lt hd)
  have htotal : p*(p-d)≤d*(2*p*k) := hb.trans hm
  by_contra! hh
  have hpos : 0 < p*(p-d*(2*k+1)) := mul_pos hp0 (sub_pos.mpr hh)
  nlinarith

/-- The surviving multiplier index must exceed a linear threshold. -/
theorem multiplier_linear_threshold (p k h d : ℤ)
    (hk : 0≤k) (hd : d≤h-2) (hb : p≤d*(2*k+1)) :
    p≤(h-2)*(2*k+1) := by
  exact hb.trans (mul_le_mul_of_nonneg_right hd (by linarith))

/-- At the Ramsey scale the stabilizer divisor is larger than k/3. -/
theorem multiplier_large_divisor (p k h : ℤ)
    (hk : 2≤k) (hp : k*k≤p) (hb : p≤(h-2)*(2*k+1)) :
    k<3*h := by
  by_contra! hh
  have hle : (h-2)*(2*k+1)≤(k-6)*(2*k+1)/3 + 1 := by
    have hnon : 0≤2*k+1 := by linarith
    have hm := mul_le_mul_of_nonneg_right (show 3*(h-2)≤k-6 by linarith) hnon
    omega
  have hmul : p*3≤(k-6)*(2*k+1) := by
    have hnon : 0≤2*k+1 := by linarith
    have hm := mul_le_mul_of_nonneg_right (show 3*(h-2)≤k-6 by linarith) hnon
    nlinarith
  nlinarith [sq_nonneg k]

end Erdos552

#print axioms Erdos552.multiplier_multiplicity_budget
#print axioms Erdos552.multiplier_multiplicity_mean
#print axioms Erdos552.multiplier_linear_threshold
#print axioms Erdos552.multiplier_large_divisor
