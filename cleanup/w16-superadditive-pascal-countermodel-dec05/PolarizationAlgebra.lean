import Mathlib

namespace Erdos77Polarization

/-- Cancel the cross-incidence count and bound the normalized square. -/
theorem normalize_cross (m l p u : ℝ) (hm : 0 < m) (hl : 0 < l)
    (hp : 0 ≤ p) (hu : u ≤ 1)
    (hc : (m*l*u)^2 ≤ l*(m*l*u+p*m*(m-1))) :
    m*l*u^2 ≤ l+p*m := by
  by_contra! h
  have h1 := mul_lt_mul_of_pos_left h (mul_pos hm hl)
  have h2 := mul_le_mul_of_nonneg_left hu (show 0 ≤ m*l^2 by positivity)
  have h3 := mul_nonneg hp (mul_nonneg hm.le hl.le)
  nlinarith only [h1, h2, h3, hc]

/-- Exact minority bound from the normalized cross-edge inequalities. -/
theorem minority_from_cross (m l p u v : ℝ) (hm : 0 < m) (hl : 0 ≤ l)
    (hlm : l ≤ m) (hp : 0 ≤ p) (hs : u+v = 1)
    (hr : m*l*u^2 ≤ l+p*m) (hb : m*l*v^2 ≤ m+p*l) :
    l ≤ 4*(p+1) := by
  have he : (u+v)^2 = 1 := by rw [hs]; norm_num
  have hsum : 1 ≤ 2*(u^2+v^2) := by
    nlinarith only [sq_nonneg (u-v), he]
  have hmul := mul_le_mul_of_nonneg_right hsum (mul_nonneg hm.le hl)
  have hpml := mul_le_mul_of_nonneg_left hlm hp
  by_contra! h
  have hcontra := mul_lt_mul_of_pos_left h hm
  nlinarith only [hmul, hr, hb, hpml, hlm, hcontra]

/-- Remove the codegree budget already consumed by the minority class. -/
theorem internal_budget (m l p d u : ℝ) (hm : 0 < m)
    (hc : m*d^2 + m^2*l*u^2 ≤ m*d + p*m*(m-1) + m*l*u) :
    d^2 ≤ d+p*(m-1)+l*u-m*l*u^2 := by
  by_contra! h
  have hh := mul_lt_mul_of_pos_left h hm
  nlinarith only [hh, hc]

#print axioms normalize_cross
#print axioms minority_from_cross
#print axioms internal_budget

end Erdos77Polarization
