import OMAStatements.S_mse_3336724
import Mathlib

private def expectedFactors (n t : ℕ) : List ℕ :=
  (6 * 2 ^ n :: 12 * 2 ^ n :: (List.range (n + 2)).map (fun j =>
    (18 * 2 ^ n) * 2 ^ j)).map (fun a => a*t+1)

def W864Expected : Prop :=
  ∀ n t k : ℕ, 10 ≤ n → 0 < t → (∀ p ∈ expectedFactors n t, p.Prime) →
    (expectedFactors n t).prod ≠ k^4+1
