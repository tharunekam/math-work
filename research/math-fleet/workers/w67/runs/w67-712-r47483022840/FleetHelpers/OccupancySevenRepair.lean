import Mathlib

open scoped BigOperators

namespace FleetHelpers.OccupancySevenRepair

/-- Fractional vertex cover bound for a finite incidence family, counting repeated
    supports as distinct row labels. -/
theorem fractional_cover_budget {α ι : Type*} [DecidableEq ι]
    (A : Finset α) (I : Finset ι) (C : α → Finset ι) (w : ι → ℚ) (d : ℚ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hcover : ∀ a ∈ A, 1 ≤ ∑ i ∈ I, (if i ∈ C a then w i else 0))
    (hdegree : ∀ i ∈ I, (∑ a ∈ A, (if i ∈ C a then (1 : ℚ) else 0)) ≤ d) :
    (A.card : ℚ) ≤ ∑ i ∈ I, w i * d := by
  classical
  calc
    (A.card : ℚ) = ∑ a ∈ A, (1 : ℚ) := by simp
    _ ≤ ∑ a ∈ A, ∑ i ∈ I, (if i ∈ C a then w i else 0) :=
      Finset.sum_le_sum hcover
    _ = ∑ i ∈ I, ∑ a ∈ A, (if i ∈ C a then w i else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ i ∈ I, w i * (∑ a ∈ A, (if i ∈ C a then (1 : ℚ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      split <;> simp_all
    _ ≤ ∑ i ∈ I, w i * d := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hdegree i hi) (hw i hi)

/-- The nonprojective total-weight-two certificate leaves only a=1. -/
theorem nonprojective_residue_budget (a : ℤ)
    (h : 7 * a + 1 ≤ 2 * (3 * a + 1)) : a ≤ 1 := by omega

/-- Fano line multiplicity forces even intersection with the exceptional support. -/
theorem fano_intersection_even (a x u : ℤ)
    (h : 2 * x + (7 * a + 1) = 3 * (3 * a + 1) - u) :
    u % 2 = 0 := by omega

theorem fano_disjoint_line_positive (a x : ℤ) (ha : 1 ≤ a)
    (h : 2 * x + (7 * a + 1) = 3 * (3 * a + 1)) :
    0 < x := by omega

end FleetHelpers.OccupancySevenRepair
