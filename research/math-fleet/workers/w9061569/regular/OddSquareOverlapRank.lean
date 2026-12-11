import Mathlib

namespace Erdos552

open scoped BigOperators

/-- The common-label kernel equations force equality within a second-label class. -/
theorem odd_overlap_equal_group {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (label : ι → κ) (y : ι → ℝ)
    (h : ∀ i, 2*y i = (∑ j, y j) +
      (∑ j, if label j = label i then y j else 0))
    (i j : ι) (hij : label i = label j) : y i = y j := by
  have hi := h i
  have hj := h j
  rw [hij] at hi
  linarith only [hi, hj]

/-- The compressed kernel equation for a group of size d. -/
theorem odd_overlap_group_equation (d a sigma : ℝ)
    (h : 2*a = sigma+d*a) : (2-d)*a = sigma := by
  linarith only [h, show (2-d)*a=2*a-d*a by ring]

/-- If a size-two group exists, the global coordinate sum vanishes. -/
theorem odd_overlap_two_group (a sigma : ℝ)
    (h : (2-2)*a = sigma) : sigma = 0 := by
  linarith

/-- In the size-two branch, every other group coefficient is zero. -/
theorem odd_overlap_other_group (d a : ℝ)
    (hd : d ≠ 2) (h : (2-d)*a = 0) : a = 0 := by
  rcases mul_eq_zero.mp h with hz | hz
  · exfalso
    apply hd
    linarith
  · exact hz

/-- The two possible kernel dimension formulas imply the uniform rank bound. -/
theorem odd_overlap_kernel_count (k z n r : ℕ)
    (hk : 2 ≤ k) (hz : 2*z ≤ k) (h : n ≤ 1 ∨ (0 < z ∧ n = z-1))
    (hr : k = n+r) : k ≤ 2*r := by
  omega

/-- The old-row squared trace budget at the uniform overlap cutoff. -/
theorem odd_overlap_old_budget (D r s : ℝ)
    (hD : 1 ≤ D) (hr : 2 ≤ r) (hs : s ≤ 2*r*D) :
    r^2*(s+3*D) ≤ 4*r^3*D := by
  have h1 : 3*D ≤ 2*r*D := by
    nlinarith only [mul_nonneg (show 0 ≤ 2*r-3 by linarith)
      (show 0 ≤ D by linarith)]
  have h2 : s+3*D ≤ 4*r*D := by linarith
  calc
    r^2*(s+3*D) ≤ r^2*(4*r*D) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
    _ = 4*r^3*D := by ring

/-- The all-new-row squared trace budget, with no heavy coordinates. -/
theorem odd_overlap_new_budget (D r s : ℝ)
    (hD : 1 ≤ D) (hr : 2 ≤ r) (hs : s ≤ 2*r*D) :
    r*((8*r-2)*s+2*(D+1)) ≤ 16*r^3*D := by
  have h1 : 2*(D+1) ≤ 4*r*D := by
    nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith)
      (show 0 ≤ D by linarith)]
  have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8*r-2 by linarith)
  have h3 : (8*r-2)*s+2*(D+1) ≤ 16*r^2*D := by
    linarith only [h1,h2,show (8*r-2)*(2*r*D)+4*r*D=16*r^2*D by ring]
  calc
    r*((8*r-2)*s+2*(D+1)) ≤ r*(16*r^2*D) :=
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ r by linarith)
    _ = 16*r^3*D := by ring

/-- Retain the smaller inertia index in the two trace budgets. -/
theorem odd_overlap_inertia_budgets (D r w s : ℝ)
    (hD : 1 ≤ D) (hr : 2 ≤ r) (hw : 1 ≤ w) (hs : s ≤ 4*w*D) :
    r^2*(s+3*D) ≤ 9*r^2*w*D ∧
      r*((8*r-2)*s+2*(D+1)) ≤ 36*r^2*w*D := by
  have h1 : 3*D ≤ 5*w*D := by
    nlinarith only [mul_nonneg (show 0 ≤ 5*w-3 by linarith)
      (show 0 ≤ D by linarith)]
  have h2 : s+3*D ≤ 9*w*D := by linarith
  have h3 : 2*(D+1) ≤ 8*w*D := by
    nlinarith [mul_nonneg (show 0 ≤ w-1 by linarith)
      (show 0 ≤ D by linarith)]
  have h4 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8*r-2 by linarith)
  have h5 : (8*r-2)*s+2*(D+1) ≤ 32*r*w*D := by
    linarith only [h3,h4,show (8*r-2)*(4*w*D)+8*w*D=32*r*w*D by ring]
  have h6 : 0 ≤ r^2*w*D := by positivity
  constructor
  · calc
      r^2*(s+3*D) ≤ r^2*(9*w*D) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
      _ = 9*r^2*w*D := by ring
  · calc
      r*((8*r-2)*s+2*(D+1)) ≤ r*(32*r*w*D) :=
        mul_le_mul_of_nonneg_left h5 (show 0 ≤ r by linarith)
      _ = 32*r^2*w*D := by ring
      _ ≤ 36*r^2*w*D := by linarith

/-- A weighted two-block trace estimate. -/
theorem odd_overlap_trace_square (a b q : ℝ)
    (ha : a^2 ≤ q) (hb : b^2 ≤ 4*q) :
    (a+b)^2 ≤ 9*q := by
  nlinarith only [ha,hb,sq_nonneg (2*a-b)]

/-- A positive order parameter can be cancelled after the trace contradiction. -/
theorem odd_overlap_trace_exclusion (D K a b : ℝ)
    (hD : 0 < D) (ht : D+1 ≤ a+b)
    (hs : (a+b)^2 ≤ K*D) : D < K := by
  have h1 : D^2 < (D+1)^2 := by nlinarith
  have h2 : (D+1)^2 ≤ (a+b)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ a+b+D+1 by linarith)]
  have h3 : D^2 < K*D := lt_of_lt_of_le h1 (le_trans h2 hs)
  by_contra! hh
  have hm := mul_le_mul_of_nonneg_right hh (le_of_lt hD)
  nlinarith only [h3,hm]

/-- Cubic growth of rank and the stronger tradeoff when one inertia index is small. -/
theorem odd_overlap_rank_growth (D r w s a b : ℝ)
    (hD : 1 ≤ D) (hr : 2 ≤ r) (hw : 1 ≤ w)
    (hs : s ≤ 2*r*D) (hsw : s ≤ 4*w*D)
    (ha : a^2 ≤ r^2*(s+3*D))
    (hb : b^2 ≤ r*((8*r-2)*s+2*(D+1)))
    (ht : D+1 ≤ a+b) :
    D < 36*r^3 ∧ D < 81*r^2*w := by
  have h1 := le_trans ha (odd_overlap_old_budget D r s hD hr hs)
  have h2 := le_trans hb (odd_overlap_new_budget D r s hD hr hs)
  have h3 : b^2 ≤ 4*(4*r^3*D) := by linarith only [h2]
  have h4 := odd_overlap_trace_square a b (4*r^3*D) h1 h3
  have h5 := odd_overlap_inertia_budgets D r w s hD hr hw hsw
  have h6 := le_trans ha h5.1
  have h7 := le_trans hb h5.2
  have h8 : b^2 ≤ 4*(9*r^2*w*D) := by linarith only [h7]
  have h9 := odd_overlap_trace_square a b (9*r^2*w*D) h6 h8
  constructor
  · apply odd_overlap_trace_exclusion D (36*r^3) a b (by linarith) ht
    linarith only [h4]
  · apply odd_overlap_trace_exclusion D (81*r^2*w) a b (by linarith) ht
    linarith only [h9]

end Erdos552

#print axioms Erdos552.odd_overlap_equal_group
#print axioms Erdos552.odd_overlap_group_equation
#print axioms Erdos552.odd_overlap_two_group
#print axioms Erdos552.odd_overlap_other_group
#print axioms Erdos552.odd_overlap_kernel_count
#print axioms Erdos552.odd_overlap_old_budget
#print axioms Erdos552.odd_overlap_new_budget
#print axioms Erdos552.odd_overlap_inertia_budgets
#print axioms Erdos552.odd_overlap_trace_square
#print axioms Erdos552.odd_overlap_trace_exclusion
#print axioms Erdos552.odd_overlap_rank_growth
