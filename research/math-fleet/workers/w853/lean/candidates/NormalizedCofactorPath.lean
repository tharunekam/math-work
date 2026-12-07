import OMAStatements.S_oeis_a085807
import Mathlib.Tactic

open scoped BigOperators

namespace MathFleet.W853

private theorem path_at_vertex (x y : ℕ → ℝ) (m : ℕ) :
    ∀ p ≤ m, (∀ i < m, y i ≤ x i ∧ y i ≤ x (i + 1)) →
      (∑ i ∈ Finset.range m, y i) + x p ≤ ∑ i ∈ Finset.range (m + 1), x i := by
  induction m with
  | zero =>
    intro p hp _
    have h : p = 0 := by omega
    simp [h]
  | succ m ih =>
    intro p hp hb
    have prev : ∀ i < m, y i ≤ x i ∧ y i ≤ x (i + 1) := by
      intro i hi
      exact hb i (by omega)
    have last := hb m (by omega)
    rw [Finset.sum_range_succ y m, Finset.sum_range_succ x (m + 1)]
    by_cases h : p ≤ m
    · linarith [ih p h prev, last.2]
    · have eq : p = m + 1 := by omega
      rw [eq]
      linarith [ih m (by omega) prev, last.1]

private theorem path_average (m : ℕ) (x y : ℕ → ℝ)
    (h : ∀ i < m, y i ≤ x i ∧ y i ≤ x (i + 1)) :
    ((m : ℝ) + 1) * (∑ i ∈ Finset.range m, y i) ≤
      (m : ℝ) * (∑ i ∈ Finset.range (m + 1), x i) := by
  have at_each (p : ℕ) (hp : p ∈ Finset.range (m + 1)) :=
    path_at_vertex x y m p (by have hmem := Finset.mem_range.mp hp; omega) h
  have summed := Finset.sum_le_sum at_each
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at summed
  linarith

/-- Two-sided band-average comparison derived from neighboring permanent minors. -/
theorem normalized_cofactor_path :
    ∀ (m : ℕ) (x y : ℕ → ℝ) (B : ℝ),
    (∀ i < m, y i ≤ B * x i ∧ y i ≤ B * x (i + 1) ∧
      x i ≤ B * y i ∧ x (i + 1) ≤ B * y i) →
    (((m : ℝ) + 1) * (∑ i ∈ Finset.range m, y i) ≤
      B * (m : ℝ) * (∑ i ∈ Finset.range (m + 1), x i)) ∧
    ((m : ℝ) * (∑ i ∈ Finset.range (m + 1), x i) ≤
      B * ((m : ℝ) + 1) * (∑ i ∈ Finset.range m, y i)) := by
  intro m x y B h
  constructor
  · have bound := path_average m (fun j => B * x j) y
      (fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩)
    rw [← Finset.mul_sum] at bound
    linarith only [bound]
  · have bound := path_average m (fun j => -x j) (fun i => -(B * y i))
      (fun i hi => ⟨neg_le_neg (h i hi).2.2.1, neg_le_neg (h i hi).2.2.2⟩)
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at bound
    linarith only [bound]

end MathFleet.W853
