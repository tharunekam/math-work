import Mathlib

open BigOperators
namespace Erdos552

/-- Missing cell slots dominate the positive difference of the cell sizes. -/
theorem triangle_slot_cell_capacity {ι : Type*} [Fintype ι]
    (s : ℕ) (t e : ι → ℕ) (h eh ell b : ℕ)
    (he : ∀ i, e i ≤ s) (hledger : ell = b + (∑ i, (t i - e i)) + (h - eh)) :
    b + (∑ i, (t i - s)) ≤ ell := by
  have hs : (∑ i, (t i - s)) ≤ ∑ i, (t i - e i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hh := he i
    omega
  omega

/-- Signed cell-size difference and the exact degree row ledger combine
    into a symmetric constraint on the endpoints of every triangle edge. -/
theorem triangle_slot_edge_budget (d k ell bu bv su sv ru rv rw : ℤ)
    (hrow : ell + (d - 1) * ru + su = k)
    (hslot : bu + sv - (d + rv - 1) * ru - rw + bv ≤ ell) :
    bu + bv + su + sv ≤ k + ru * rv + rw := by
  nlinarith

/-- The endpoint budgets sum over any finite collection of oriented edges. -/
theorem triangle_slot_sum_budget {ι : Type*} [Fintype ι]
    (x y : ι → ℤ) (k : ℤ) (h : ∀ i, x i + y i ≤ k) :
    (∑ i, (x i + y i)) ≤ ∑ _i : ι, k := by
  exact Finset.sum_le_sum (fun i _ => h i)

/-- The normalized triangle-weighted moment gives a variance obstruction. -/
theorem triangle_slot_variance (rho alpha beta variance : ℝ)
    (h : 2 * (rho * (1 - rho) - variance + alpha * (1 - rho)) ≤
      beta * (1 - rho)) :
    (rho + alpha - beta / 2) * (1 - rho) ≤ variance := by
  nlinarith

/-- Exact arithmetic exclusion for a two-degree near-square profile. -/
theorem triangle_slot_profile_gap (d k bu bv su sv : ℝ)
    (hd : 20000 ≤ d) (hk : k ≤ 3 * d / 2)
    (hbu : 17 * d / 50 ≤ bu) (hbv : 17 * d / 50 ≤ bv)
    (hsu : 17 * d / 40 ≤ su) (hsv : 17 * d / 40 ≤ sv) :
    ¬ (bu + bv + su + sv ≤ k + 1) := by
  linarith

/-- The mixing lower bound exceeds the prescribed triangle-free capacity. -/
theorem triangle_slot_mass_gap (mass capacity error : ℝ)
    (hm : 49 / 100 ≤ mass) (hc : capacity ≤ 7 / 20)
    (he : error ≤ 1 / 50) : ¬ (mass - error ≤ capacity) := by
  linarith

end Erdos552

#print axioms Erdos552.triangle_slot_cell_capacity
#print axioms Erdos552.triangle_slot_edge_budget
#print axioms Erdos552.triangle_slot_sum_budget
#print axioms Erdos552.triangle_slot_variance
#print axioms Erdos552.triangle_slot_profile_gap
#print axioms Erdos552.triangle_slot_mass_gap
