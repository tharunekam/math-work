import Mathlib

open scoped BigOperators

namespace MathFleet.W28.SharpEulerExpected

/-- Expected public theorem, expressed using just standard finite products.
This module is independent of the candidate's declarations. -/
def sharpGap : Prop :=
  ∀ {a b : ℕ}, 0 < a → 0 < b → ∀ (p : ℕ → ℕ), (∀ i, 2 ≤ p i) →
    Monotone p → ∀ r : ℕ,
      (∀ j ≤ r, b * (∏ i ∈ Finset.range j, (p i - 1)) ≠
        a * (∏ i ∈ Finset.range j, p i)) →
      ((a : ℝ) / b) / ((((a + 1) ^ (2 ^ r) : ℕ) : ℝ) - 1) ≤
        |((∏ i ∈ Finset.range r, (p i - 1) : ℕ) : ℝ) /
            ((∏ i ∈ Finset.range r, p i : ℕ) : ℝ) - (a : ℝ) / b|

end MathFleet.W28.SharpEulerExpected

def W28Expected : Prop := MathFleet.W28.SharpEulerExpected.sharpGap
