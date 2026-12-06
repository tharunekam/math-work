import Mathlib

namespace Erdos165.WeightedQuotientCompression

open scoped BigOperators

/-- Losing weight from quotient fibers is equivalent to meeting the
corresponding rank demand. All arithmetic is in naturals. -/
theorem cap_iff_loss {Q : Type*} [DecidableEq Q]
    (J : Finset Q) (r w : Q → ℕ) (q A : ℕ)
    (hw : ∀ i ∈ J, w i ≤ r i) :
    q + (∑ i ∈ J, w i) ≤ A ↔
      q + (∑ i ∈ J, r i) ≤ A + (∑ i ∈ J, (r i - w i)) := by
  have hsum : (∑ i ∈ J, w i) + (∑ i ∈ J, (r i - w i)) =
      ∑ i ∈ J, r i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := hw i hi
    omega
  omega

/-- Exact capacity of a single quotient fiber. -/
theorem single_fiber_cap (r q A w : ℕ) (hq : q ≤ A) :
    (w ≤ r ∧ q + w ≤ A) ↔ w ≤ min r (A - q) := by
  rw [le_min_iff]
  omega

/-- A positive finite sum has a positive summand. -/
theorem positive_support {Q : Type*} [DecidableEq Q]
    (J : Finset Q) (d : Q → ℕ) (h : 1 ≤ ∑ i ∈ J, d i) :
    ∃ i ∈ J, 0 < d i := by
  classical
  by_contra hn
  have hz : ∀ i ∈ J, d i = 0 := by
    intro i hi
    by_contra hne
    exact hn ⟨i, hi, by omega⟩
  have hs : (∑ i ∈ J, d i) = 0 := by
    apply Finset.sum_eq_zero
    exact hz
  omega

/-- Selecting a transversal suffices for a unit demand. -/
theorem indicator_meets_unit {Q : Type*} [DecidableEq Q]
    (J T : Finset Q) (h : ∃ i ∈ J, i ∈ T) :
    1 ≤ ∑ i ∈ J, (if i ∈ T then 1 else 0 : ℕ) := by
  obtain ⟨i, hi, hit⟩ := h
  have hh := Finset.single_le_sum
    (f := fun j : Q => (if j ∈ T then 1 else 0 : ℕ))
    (fun j _ => Nat.zero_le _) hi
  simpa [hit] using hh

/-- The cost of a unit-loss transversal is its cardinality. -/
theorem indicator_cost {Q : Type*} [DecidableEq Q]
    (B T : Finset Q) (hT : T ⊆ B) :
    (∑ i ∈ B, (if i ∈ T then 1 else 0 : ℕ)) = T.card := by
  classical
  have he : B.filter (fun i => i ∈ T) = T := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hi
      exact ⟨hT hi, hi⟩
  rw [← Finset.sum_filter]
  rw [he]
  simp

end Erdos165.WeightedQuotientCompression

#print axioms Erdos165.WeightedQuotientCompression.cap_iff_loss
#print axioms Erdos165.WeightedQuotientCompression.single_fiber_cap
#print axioms Erdos165.WeightedQuotientCompression.positive_support
#print axioms Erdos165.WeightedQuotientCompression.indicator_meets_unit
#print axioms Erdos165.WeightedQuotientCompression.indicator_cost
