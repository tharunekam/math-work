import Mathlib

namespace Erdos552

/-- An arbitrary repeated-overlap cutoff. -/
theorem odd_rank_growth_overlap (k T : ℝ)
    (hk : 0 ≤ k) (hT : k ≤ T) :
    k*(k-1) ≤ (T-1)*k := by
  nlinarith [mul_nonneg hk (sub_nonneg.mpr hT)]

/-- Bound the full new-light row square mass. -/
theorem odd_rank_growth_light_budget (D r s T : ℝ)
    (hD : 1 ≤ D) (hr : 1 ≤ r) (hs : s ≤ 2*r*D)
    (hT : 1 ≤ T) :
    2*s+2*(D+1)+4*(T-1)*s ≤ 8*r*D*T := by
  have h1 : 2*(D+1) ≤ 4*r*D := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ D by linarith)]
  have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*T-2 by linarith)
  linarith only [h1, show (4*T-2)*s ≤ (4*T-2)*(2*r*D) from h2,
    show (4*T-2)*(2*r*D)+4*r*D=8*r*D*T by ring,
    show 2*s+2*(D+1)+4*(T-1)*s=(4*T-2)*s+2*(D+1) by ring]

/-- For x>=1, the fourth power dominates x. -/
theorem odd_rank_growth_power_four (x : ℝ) (hx : 1 ≤ x) :
    x ≤ x^4 := by
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ x^2 := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
  have h2 : 1 ≤ x^2 := by linarith
  have h4 : x^2 ≤ x^4 := by
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h2)]
  linarith

/-- The old trace contribution is at most 3 r x^5 under the assumed small rank. -/
theorem odd_rank_growth_old_bound (x r a : ℝ)
    (hx : 1 ≤ x) (hr : 0 ≤ r) (hrx : r ≤ x)
    (ha : 0 ≤ a) (h : a^2 ≤ r^2*(2*r+3)*x^6) :
    a ≤ 3*r*x^5 := by
  have hx0 : 0 ≤ x := by linarith
  have hp := odd_rank_growth_power_four x hx
  have h4 : 1 ≤ x^4 := by linarith
  have hc : 2*r+3 ≤ 9*x^4 := by linarith
  have hm := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ r^2*x^6 by positivity)
  have hs : a^2 ≤ (3*r*x^5)^2 := by
    calc
      a^2 ≤ r^2*(2*r+3)*x^6 := h
      _ = (2*r+3)*(r^2*x^6) := by ring
      _ ≤ 9*x^4*(r^2*x^6) := hm
      _ = (3*r*x^5)^2 := by ring
  have hn : 0 ≤ 3*r*x^5 := by positivity
  by_contra! hh
  have hh' := mul_pos (sub_pos.mpr hh) (show 0 < a+3*r*x^5 by linarith)
  nlinarith only [hs, hh']

/-- The light trace contribution after the cutoff optimization. -/
theorem odd_rank_growth_light_bound (x r b T : ℝ)
    (hx : 1 ≤ x) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hT : T ≤ 2*x^4) (h : b^2 ≤ 8*r^2*x^6*T) :
    b ≤ 4*r*x^5 := by
  have hx0 : 0 ≤ x := by linarith
  have hm := mul_le_mul_of_nonneg_left hT
    (show 0 ≤ 8*r^2*x^6 by positivity)
  have hs : b^2 ≤ (4*r*x^5)^2 := by
    calc
      b^2 ≤ 8*r^2*x^6*T := h
      _ ≤ 8*r^2*x^6*(2*x^4) := hm
      _ = (4*r*x^5)^2 := by ring
  have hn : 0 ≤ 4*r*x^5 := by positivity
  by_contra! hh
  have hh' := mul_pos (sub_pos.mpr hh) (show 0 < b+4*r*x^5 by linarith)
  nlinarith only [hs, hh']

/-- Heavy coordinate constant mass never reaches two. -/
theorem odd_rank_growth_constant_mass (D : ℝ) :
    (D+1)^2 < 2*(D^2+D+1) := by
  nlinarith [sq_nonneg D]

/-- A scalar contradiction when rank is at most x/12 and D=x^6. -/
theorem odd_rank_growth_exclusion (x r a b c e : ℝ)
    (hx : 1 ≤ x) (hr : 1 ≤ r) (hsmall : 12*r ≤ x)
    (ha : a ≤ 3*r*x^5) (hb : b ≤ 4*r*x^5)
    (hc : c ≤ 4*r*x^5) (he : e < 2)
    (htrace : x^6+1 ≤ a+b+c+e) : False := by
  have hx12 : 12 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hp : 1 ≤ x^5 := by
    have h4 : 1 ≤ x^4 := le_trans hx (odd_rank_growth_power_four x hx)
    have hm := mul_le_mul_of_nonneg_right h4 hx0
    nlinarith only [hm, hx]
  have h6 : 12 ≤ x^6 := by
    have hm := mul_le_mul_of_nonneg_right hp hx0
    nlinarith only [hm, hx12]
  have hm := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ x^5 by positivity)
  have hsum : x^6+1 < 11*r*x^5+2 := by linarith
  nlinarith only [hm, hsum, h6]

end Erdos552

#print axioms Erdos552.odd_rank_growth_overlap
#print axioms Erdos552.odd_rank_growth_light_budget
#print axioms Erdos552.odd_rank_growth_power_four
#print axioms Erdos552.odd_rank_growth_old_bound
#print axioms Erdos552.odd_rank_growth_light_bound
#print axioms Erdos552.odd_rank_growth_constant_mass
#print axioms Erdos552.odd_rank_growth_exclusion
