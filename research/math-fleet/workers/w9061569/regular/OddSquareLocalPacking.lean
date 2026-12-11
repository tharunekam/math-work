import Mathlib

namespace Erdos552

open scoped BigOperators

/-- Local cover multiplication gives the exact rectangular identity. -/
theorem odd_local_incidence_identity {H M C : Type*} [Fintype H] [Fintype C]
    (Y : H → M → ℤ) (X : H → C → ℤ) (R : M → C → ℤ)
    (hcover : ∀ h b, Y h b + (∑ u, X h u * R b u) = 1) (b c : M) :
    (∑ u, (∑ h, Y h b * X h u) * R c u) =
      (∑ h, Y h b) - (∑ h, Y h b * Y h c) := by
  calc
    _ = ∑ u, ∑ h, Y h b * (X h u * R c u) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ = ∑ h, ∑ u, Y h b * (X h u * R c u) := by rw [Finset.sum_comm]
    _ = ∑ h, Y h b * (1 - Y h c) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [← Finset.mul_sum]
      have hh := hcover h c
      have heq : (∑ u, X h u * R c u) = 1 - Y h c := by linarith
      rw [heq]
    _ = _ := by simp [mul_sub, Finset.sum_sub_distrib]

/-- Summing pointwise demand-plus-incidence bounds on a cut side. -/
theorem odd_local_cut_sum {ι : Type*} [Fintype ι]
    (d r : ι → ℤ) (e : ℤ) (hp : ∀ i, d i + r i ≤ e) :
    (∑ i, d i) + (∑ i, r i) ≤ (∑ _i : ι, e) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => hp i)

/-- Local packing gives the sharpened parallel bound and its equality case. -/
theorem odd_local_parallel_cap (a tb tc mu y : ℤ)
    (hb : a ≤ tb) (hc : a ≤ tc) (hy : y ≤ 1)
    (hp : tb-y ≤ 2*a-1-mu) (hq : tc-y ≤ 2*a-1-mu) :
    mu ≤ a ∧ (mu=a → tb=a ∧ tc=a ∧ y=1) := by omega

/-- Combine the local cut sum with the simple high-label degree capacity. -/
theorem odd_local_cut_capacity (a b e y : ℤ)
    (hs : y+e ≤ b*e) (hy : b*(a+1-b) ≤ y) :
    b*(a+1-b) ≤ (b-1)*e := by nlinarith only [hs,hy]

/-- No two-edge even cut can have a smaller side below a. -/
theorem odd_local_two_edge_side (a b : ℤ)
    (hb : 2 ≤ b) (hc : b*(a+1-b) ≤ 2*(b-1)) :
    a ≤ b := by
  by_contra hn
  have h : 0 ≤ a-1-b := by omega
  have hb0 : 0 ≤ b := by omega
  nlinarith [mul_nonneg hb0 h]

/-- If the smaller side is a, the two crossing low vertices have no degree excess. -/
theorem odd_local_two_edge_counts (a d1 d2 c y : ℤ)
    (h1 : 0 ≤ d1 ∧ d1 ≤ 1) (h2 : 0 ≤ d2 ∧ d2 ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hy : y=2*a+d1+d2-2*c)
    (hu : y≤2*a-2) :
    d1=0 ∧ d2=0 ∧ c=1 ∧ y=2*a-2 := by omega

/-- The zero-Y-row cover gives an exact non-high incidence budget. -/
theorem odd_local_two_edge_budget (a d1 d2 j1 j2 c y : ℤ)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hj1 : 0 ≤ j1) (hj2 : 0 ≤ j2)
    (hc : 0 ≤ c ∧ c ≤ 1)
    (h1 : d1+j1≤c) (h2 : d2+j2≤c)
    (hy : y=2*a+d1+d2-2*c) :
    j1+j2≤2*a-y ∧ j1+j2≤2 ∧
      (c=0 → d1=0 ∧ d2=0 ∧ j1=0 ∧ j2=0) := by omega

/-- A nonnegative integer slack sum of at most four bounds the number of defects
through the lower bound one per strict defect. -/
theorem odd_local_balanced_slack (a y defects slack : ℤ)
    (hy : 2*a-2 ≤ y) (hs : slack=4*a-2*y)
    (hd : defects ≤ slack) : defects ≤ 4 := by omega

end Erdos552

#print axioms Erdos552.odd_local_incidence_identity
#print axioms Erdos552.odd_local_cut_sum
#print axioms Erdos552.odd_local_parallel_cap
#print axioms Erdos552.odd_local_cut_capacity
#print axioms Erdos552.odd_local_two_edge_side
#print axioms Erdos552.odd_local_two_edge_counts
#print axioms Erdos552.odd_local_two_edge_budget
#print axioms Erdos552.odd_local_balanced_slack
