import Mathlib

namespace Erdos552

open scoped BigOperators

theorem twin_leave_row_transfer {ι : Type*} [Fintype ι]
    (L : ι → ι → ℝ) (x y : ι → ℝ)
    (hker : ∀ z : ι → ℝ, (∀ j, ∑ k, z k * L k j = 0) → ∀ j, z j = 0)
    (h : ∀ j, ∑ k, x k * L k j = ∑ k, y k * L k j) : x = y := by
  have hz : ∀ j, ∑ k, (x k - y k) * L k j = 0 := by
    intro j
    simp only [sub_mul, Finset.sum_sub_distrib, h j, sub_self]
  funext j
  exact sub_eq_zero.mp (hker (fun k => x k - y k) hz j)

theorem twin_leave_common_support {ι : Type*} (x y : ι → ℝ)
    (hxy : x = y)
    (hpair : ∀ i j, i ≠ j → x i = 1 → y i = 1 → x j = 1 → y j = 1 → False)
    {i j : ι} (hi : x i = 1) (hj : x j = 1) : i = j := by
  by_contra hn
  exact hpair i j hn hi (hxy ▸ hi) hj (hxy ▸ hj)

theorem localized_leave_capacity (t k u s : ℝ)
    (ht : 1 ≤ t) (hk : 0 ≤ k) (hu : 0 ≤ u)
    (hs : t * k ≤ s) (hp : s*s ≤ u*(t*(t-1)+s)) :
    t*k*k ≤ u*(t-1+k) := by
  by_cases h : t*k ≤ u
  · have h1 := mul_nonneg (sub_nonneg.mpr h) hk
    have h2 := mul_nonneg hu (sub_nonneg.mpr ht)
    nlinarith only [h1,h2]
  · have h' : u < t*k := lt_of_not_ge h
    have hs' : 0 ≤ s := le_trans (mul_nonneg (by linarith) hk) hs
    have hprod := mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ s+t*k-u by linarith)
    have hh : 0 ≤ t*(u*(t-1+k)-t*k*k) := by
      nlinarith only [hp,hprod]
    by_contra! hn
    have hh' := mul_neg_of_pos_of_neg (show 0 < t by linarith) (sub_neg.mpr hn)
    linarith

theorem twin_midband_third (d t u : ℝ) (hd : 16 ≤ d) (ht : d-3 ≤ t)
    (hc : t*(d-1)^2 ≤ u*(t+d-2)) : d^2 ≤ 3*u := by
  by_contra! h
  have h1 := mul_pos (sub_pos.mpr h) (show 0 < t+d-2 by linarith)
  have hcoef : 0 ≤ 3*(d-1)^2-d^2 := by
    have h0 := mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ 2*d-6 by linarith)
    nlinarith only [h0]
  have h2 := mul_nonneg (sub_nonneg.mpr ht) hcoef
  have h3 : 0 < 3*(d-3)*(d-1)^2-d^2*(2*d-5) := by
    have h0 := mul_nonneg (sq_nonneg d) (show 0 ≤ d-10 by linarith)
    nlinarith only [h0,hd]
  nlinarith only [h1,h2,h3,hc]

theorem twin_separator_order (r : ℝ) (hr : 7 ≤ r) :
    r*(r-5) < (2*r-1)*(2*r-2)+1 := by
  nlinarith [sq_nonneg r]

end Erdos552

#print axioms Erdos552.twin_leave_row_transfer
#print axioms Erdos552.twin_leave_common_support
#print axioms Erdos552.localized_leave_capacity
#print axioms Erdos552.twin_midband_third
#print axioms Erdos552.twin_separator_order
