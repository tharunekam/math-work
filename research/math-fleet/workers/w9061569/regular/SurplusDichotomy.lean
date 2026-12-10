import Mathlib

namespace Erdos552

/-- The row-product bound forces a bounded or nearly maximal surplus. -/
theorem surplus_light_or_heavy (q t s B M z : ℤ)
    (hq : 0 < q) (ht : 0 ≤ t) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hqt : 4*t ≤ q) (hqs : 4*s ≤ q)
    (hM : M = t+s+4*B)
    (hprod : z > s → (q-t-z)*(z-s) ≤ B*q) :
    z ≤ M ∨ q-M ≤ z := by
  by_cases hz : z ≤ s
  · left; linarith
  · have hzs : 0 < z-s := by omega
    have hp := hprod (lt_of_not_ge hz)
    by_cases hhalf : 2*z ≤ q
    · left
      have hfac : q ≤ 4*(q-t-z) := by linarith
      have hm := mul_le_mul_of_nonneg_right hfac (le_of_lt hzs)
      have hbound : q*(z-s) ≤ 4*B*q := by nlinarith only [hm, hp]
      have hzbound : z-s ≤ 4*B := by
        by_contra! h
        have hh := mul_pos hq (show 0 < z-s-4*B by omega)
        nlinarith only [hh, hbound]
      linarith
    · right
      by_cases hf : q-t-z ≤ 0
      · linarith
      · have hfac : q ≤ 4*(z-s) := by omega
        have hm := mul_le_mul_of_nonneg_left hfac (show 0 ≤ q-t-z by omega)
        have hbound : (q-t-z)*q ≤ 4*B*q := by nlinarith only [hm, hp]
        have hzbound : q-t-z ≤ 4*B := by
          by_contra! h
          have hh := mul_pos hq (show 0 < q-t-z-4*B by omega)
          nlinarith only [hh, hbound]
        linarith

/-- The integer supporting line is sharper than real Cauchy when the mean is fractional. -/
theorem surplus_integer_supporting_line (z a : ℤ) :
    (2*a+1)*z-a*(a+1) ≤ z^2 := by
  by_cases h : z ≤ a
  · have hm := mul_nonneg_of_nonpos_of_nonpos
      (show z-a ≤ 0 by omega) (show z-a-1 ≤ 0 by omega)
    nlinarith only [hm]
  · have hm := mul_nonneg (show 0 ≤ z-a by omega) (show 0 ≤ z-a-1 by omega)
    nlinarith only [hm]

/-- Allocating the remaining mass to the low-degree class gives a valid upper bound. -/
theorem surplus_allocate_mass (t a x R : ℤ) (ha : a ≤ t) (hx : x ≤ R) :
    (2*t-2*a)*x-R ≤ (2*t-2*a-1)*R := by
  have h := mul_nonneg (show 0 ≤ 2*t-2*a by omega) (show 0 ≤ R-x by omega)
  nlinarith only [h]

/-- The heavy ordinary vertex gives the larger of the two affine upper bounds. -/
theorem surplus_heavy_upper_compare (q t a c S F : ℤ) (ha : a ≤ t) :
    F+2*t*q-q^2+(2*t-2*a-1)*(S-q)+a*(a+1)*(c-1) ≤
    F-(q-t)^2+(2*t-2*a-1)*(S-q+t)+a*(a+1)*c := by
  have h := surplus_integer_supporting_line (t-a) 0
  nlinarith only [h]

private def surplusUpper (q t s a : ℤ) : ℤ :=
  let n := q*q+q+1-t
  let c := (t+1)*(q-t)+s
  let S := (q+t+1)*c-(t+1)*n
  let F := c*(c-1)-(2*t+1)*S-t*(t+1)*(n-c)-t*(n-2*c)
  F-(q-t)^2+(2*t-2*a-1)*(S-q+t)+a*(a+1)*c

/-- Exact cancellation of the quadratic coefficient in the heavy upper bound. -/
theorem surplus_heavy_coefficient (q t s a : ℤ) :
    surplusUpper q t s a = surplusUpper 0 t s a +
      ((t+1)*(a*(a+1)-t^2)+2*(t-a)*(s-1))*q := by
  unfold surplusUpper
  ring

end Erdos552

#print axioms Erdos552.surplus_light_or_heavy
#print axioms Erdos552.surplus_integer_supporting_line
#print axioms Erdos552.surplus_allocate_mass
#print axioms Erdos552.surplus_heavy_upper_compare
#print axioms Erdos552.surplus_heavy_coefficient
