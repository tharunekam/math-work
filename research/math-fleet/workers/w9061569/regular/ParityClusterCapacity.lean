import Mathlib

namespace Erdos552

open scoped BigOperators

private theorem capacity_int_le_sq (x : ℤ) : x ≤ x^2 := by
  by_cases h : 1 ≤ x
  · have hp := mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ x-1 by omega)
    nlinarith only [hp]
  · have hp := mul_nonneg_of_nonpos_of_nonpos (show x ≤ 0 by omega)
        (show x-1 ≤ 0 by omega)
    nlinarith only [hp]

/-- Each integral block sum of unit magnitude consumes at least one unit
of squared energy; this holds even with signed coordinates. -/
theorem parity_cluster_unit_block {V : Type*} (S : Finset V) (z : V → ℤ)
    (h : (∑ v ∈ S, z v) = 1 ∨ (∑ v ∈ S, z v) = -1) :
    1 ≤ ∑ v ∈ S, (z v)^2 := by
  classical
  have hp : (∑ v ∈ S, z v) ≤ ∑ v ∈ S, (z v)^2 :=
    Finset.sum_le_sum fun v _ => capacity_int_le_sq (z v)
  have hn : (∑ v ∈ S, -z v) ≤ ∑ v ∈ S, (z v)^2 := by
    apply Finset.sum_le_sum
    intro v _
    simpa only [neg_sq] using capacity_int_le_sq (-z v)
  rw [Finset.sum_neg_distrib] at hn
  rcases h with h | h <;> omega

/-- Distinct unit-block requirements cost their number of energy units. -/
theorem parity_cluster_block_budget {I V : Type*} (T : Finset I)
    (S : I → Finset V) (z : V → ℤ)
    (h : ∀ i ∈ T, (∑ v ∈ S i, z v) = 1 ∨ (∑ v ∈ S i, z v) = -1) :
    (T.card : ℤ) ≤ ∑ i ∈ T, ∑ v ∈ S i, (z v)^2 := by
  classical
  have hh : (∑ i ∈ T, (1 : ℤ)) ≤ ∑ i ∈ T, ∑ v ∈ S i, (z v)^2 :=
    Finset.sum_le_sum fun i hi => parity_cluster_unit_block (S i) z (h i hi)
  simpa using hh

/-- The complementary energy must also cancel the signed sum of the
unit-block requirements. -/
theorem parity_cluster_signed_capacity {V : Type*} (R : Finset V)
    (z : V → ℤ) (t s E : ℤ)
    (hcancel : (∑ v ∈ R, z v) = -s)
    (hbudget : t + (∑ v ∈ R, (z v)^2) ≤ E) :
    t + |s| ≤ E := by
  classical
  have hp : (∑ v ∈ R, z v) ≤ ∑ v ∈ R, (z v)^2 :=
    Finset.sum_le_sum fun v _ => capacity_int_le_sq (z v)
  have hn : (∑ v ∈ R, -z v) ≤ ∑ v ∈ R, (z v)^2 := by
    apply Finset.sum_le_sum
    intro v _
    simpa only [neg_sq] using capacity_int_le_sq (-z v)
  rw [Finset.sum_neg_distrib] at hn
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]
    omega
  · rw [abs_of_neg (lt_of_not_ge hs)]
    omega

end Erdos552

#print axioms Erdos552.parity_cluster_unit_block
#print axioms Erdos552.parity_cluster_block_budget
#print axioms Erdos552.parity_cluster_signed_capacity
