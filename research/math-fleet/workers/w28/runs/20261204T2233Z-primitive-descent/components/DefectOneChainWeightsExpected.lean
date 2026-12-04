import Mathlib

def W28Expected : Prop :=
  ∀ X : ℝ, 4 ≤ X →
    Summable (fun j : ℕ => 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ∧
      (∑' j : ℕ, 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ≤
        (25 / 16 : ℝ) * (1 / (Real.log (2 * X)) ^ 2)
