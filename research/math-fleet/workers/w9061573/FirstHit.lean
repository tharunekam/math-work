import Mathlib

open Finset

namespace Erdos25FirstHit

/-- Finite summation by parts, with the terminal weight at index `N`. -/
theorem abel (x w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, x i * w i) = (∑ i ∈ range N, x i) * w N +
      ∑ i ∈ range N, (∑ j ∈ range (i+1), x j) * (w i - w (i+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ] at ih ⊢
    rw [ih]
    ring

/-- Prefix domination transfers to every decreasing nonnegative weight. -/
theorem weighted_le_of_prefix_le {x y w : ℕ → ℝ} (N : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hdec : ∀ i, w (i+1) ≤ w i)
    (hpre : ∀ t ≤ N, (∑ i ∈ range t, x i) ≤ ∑ i ∈ range t, y i) :
    (∑ i ∈ range N, x i * w i) ≤ ∑ i ∈ range N, y i * w i := by
  rw [abel x w N, abel y w N]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (hpre N le_rfl) (hw N)
  · apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hpre (i+1) (mem_range.mp hi))
      (sub_nonneg.mpr (hdec i))

/-- Count in an initial segment of a periodic zero-one word after removing full
periods. Here `c` is the number of allowed letters in a period, and `s` is the
number present in its remaining `r` positions. -/
theorem remainder_discrepancy {rho r c s : ℝ} (hrho : 0 ≤ rho)
    (hsr : s ≤ r) (hsc : s ≤ c) :
    s - rho * r ≤ (1-rho) * min r c := by
  rcases le_total r c with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    have := mul_le_mul_of_nonneg_left h hrho
    linarith

/-- All children outside the selected groups lie in either an unselected
parent region or a selected group's deficit. This finite-cover form avoids
assuming countable subadditivity of upper logarithmic density. -/
theorem cover_deficits {ι α : Type*} (P C : ι → Set α)
    (covered : ∀ j, C j ⊆ P j) (tail chosen : Set ι) :
    ((⋃ j ∈ tail, C j) \ (⋃ j ∈ chosen, C j)) ⊆
      (((⋃ j ∈ tail, P j) \ (⋃ j ∈ chosen, P j)) ∪
        ⋃ j ∈ chosen, (P j \ C j)) := by
  intro x hx
  rcases hx with ⟨hC, hn⟩
  simp only [Set.mem_iUnion] at hC
  obtain ⟨j, hj, hxj⟩ := hC
  by_cases hP : x ∈ ⋃ j ∈ chosen, P j
  · right
    simp only [Set.mem_iUnion] at hP ⊢
    obtain ⟨k, hk, hxk⟩ := hP
    refine ⟨k, hk, hxk, ?_⟩
    intro hc
    apply hn
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hc⟩⟩
  · left
    exact ⟨Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, covered j hxj⟩⟩, hP⟩

end Erdos25FirstHit

#print axioms Erdos25FirstHit.abel
#print axioms Erdos25FirstHit.weighted_le_of_prefix_le
#print axioms Erdos25FirstHit.remainder_discrepancy
#print axioms Erdos25FirstHit.cover_deficits
