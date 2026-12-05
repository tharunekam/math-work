import Mathlib

open scoped BigOperators

def W28Expected : Prop :=
  ∀ (m z : ℕ) (F : ℝ) (s : Finset ℕ) (f : ℕ → ℝ),
    z ≤ m →
    (3 : ℝ) / 4 * (1 + 1 / 4294967296) ≤ F →
    (∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) →
    (∑ i ∈ s, f i) ≤ 2 * (1 / ((z : ℝ) - 1)) + (1 / ((z : ℝ) - 1)) ^ 2 →
    F * (∏ i ∈ s, (1 - f i)) ≤ (3 : ℝ) / 4 + 1 / (4 * (m : ℝ)) →
    z ≤ 68719476736
