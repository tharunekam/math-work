import Mathlib

open scoped BigOperators

private def maskProbability (A m : Finset ℕ) : ℝ :=
  ∏ p ∈ A, if p ∈ m then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)

private def eulerValue (m : Finset ℕ) : ℝ :=
  ∏ p ∈ m, (1 - 1 / (p : ℝ))

def W28Expected : Prop :=
  ∀ (A m Q : Finset ℕ) (U x : ℝ), 0 < U → 0 < eulerValue m →
    (∀ q ∈ Q, q ∈ A ∧ q ∉ m ∧ 1 < q ∧ U ≤ 8 * (q : ℝ) ∧ 4 * (q : ℝ) ≤ U) →
    0 ≤ eulerValue m - x → eulerValue m - x ≤ 2 * (eulerValue m / U) →
    (∑ T ∈ Q.image (fun q => insert q m), maskProbability A T) =
        maskProbability A m * ∑ q ∈ Q, 1 / ((q : ℝ) - 1) ∧
    ∀ T ∈ Q.image (fun q => insert q m),
      x - 8 * (eulerValue m / U) ≤ eulerValue T ∧ eulerValue T ≤ x - 2 * (eulerValue m / U)
