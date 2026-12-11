import Mathlib

namespace Erdos552

/-- Wrong-gap rows without another wrong neighbor require at least two
correct-gap neighbors, with pair capacities disjoint at the wrong row. -/
theorem wrong_gap_incidence_budget (s w b g a bad other dbl : ℤ)
    (hpart : g - a = bad + other + dbl)
    (hbad : bad ≤ b) (hother : other ≤ w - 1)
    (hdbl : 2 * dbl ≤ s - w) :
    2 * a ≥ 2 * g - 2 * b - w - s + 2 := by omega

/-- A large internal marked degree transfers to every outside neighbor. -/
theorem wrong_gap_outside_transfer (s k h ai av : ℤ)
    (hwalk : ai + k - av - h ≤ s) :
    ai + k - s - h ≤ av := by omega

/-- Exact second-moment bound on the number of large marked neighborhoods. -/
theorem wrong_gap_high_row_count {ι : Type*} (U : Finset ι)
    (a : ι → ℤ) (s : ℤ) (hs : 12 ≤ s)
    (ha : ∀ v ∈ U, s ≤ 3 * a v)
    (hcap : ∑ v ∈ U, a v * (a v - 1) ≤ s * (s - 1)) :
    U.card ≤ 11 := by
  classical
  have hlocal : ∀ v ∈ U, s * s ≤ 12 * (a v * (a v - 1)) := by
    intro v hv
    have h1 := ha v hv
    have h2 : s ≤ 4 * (a v - 1) := by omega
    have hs0 : 0 ≤ s := by omega
    have h3 : 0 ≤ 3 * a v := by omega
    have hm := mul_le_mul h1 h2 hs0 h3
    nlinarith only [hm]
  have hsum := Finset.sum_le_sum hlocal
  have hsum' : (U.card : ℤ) * (s * s) ≤
      12 * (∑ v ∈ U, a v * (a v - 1)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum] using hsum
  by_contra! hcontra
  have hn : (12 : ℤ) ≤ (U.card : ℤ) := by exact_mod_cast hcontra
  have hm := mul_le_mul_of_nonneg_right hn (mul_nonneg (show 0 ≤ s by omega) (show 0 ≤ s by omega))
  have hc := mul_le_mul_of_nonneg_left hcap (show (0 : ℤ) ≤ 12 by norm_num)
  nlinarith only [hm, hsum', hc, hs]

/-- A nearly full internal marked neighborhood cannot have any outside
neighbor, because the transferred large neighborhood would overlap twice. -/
theorem wrong_gap_pole_exclusion (s C k h ai av : ℤ)
    (hs : 4 * C + 23 < s)
    (hk : s - C ≤ k) (hh : h ≤ C)
    (hai : s - C - 11 ≤ ai)
    (hav : ai + k - s - h ≤ av)
    (hpair : ai + av ≤ s + 1) : False := by omega

/-- The order is in a short one-sided band after extracting an internal
pole of degree p from the marked set. -/
theorem wrong_gap_core_order (t g h E p N : ℤ)
    (hE : 0 ≤ E ∧ E ≤ h)
    (hcount : N = t * (g + 1) + h - E - (p - 1)) :
    t * (g + 1) - (p - 1) ≤ N ∧
      N ≤ t * (g + 1) - (p - 1) + h := by omega

/-- At the core boundary with a pole, the marked core must have degree
strictly above the ordinary degree t+1. -/
theorem wrong_gap_core_higher (t g h E p ell : ℤ)
    (ht : 2 ≤ t) (hp : h + 1 < p) (hE : 0 ≤ E)
    (hell : 0 ≤ ell) (hne : g ≠ t + 1)
    (hledger : ell = (t - 1) * (g - t) + h - E - (p - 1)) :
    t + 2 ≤ g := by
  by_contra! hbad
  have hg : g - t ≤ 0 := by omega
  have ht0 : 0 ≤ t - 1 := by omega
  have hm := mul_nonpos_of_nonneg_of_nonpos ht0 hg
  omega

end Erdos552

#print axioms Erdos552.wrong_gap_incidence_budget
#print axioms Erdos552.wrong_gap_outside_transfer
#print axioms Erdos552.wrong_gap_high_row_count
#print axioms Erdos552.wrong_gap_pole_exclusion
#print axioms Erdos552.wrong_gap_core_order
#print axioms Erdos552.wrong_gap_core_higher
