import OMAStatements.S_mse_3336724
import Mathlib

private def allRankExpectedFactors (n t : ℕ) : List ℕ :=
  (6 * 2 ^ n :: 12 * 2 ^ n :: (List.range (n + 2)).map (fun j =>
    (18 * 2 ^ n) * 2 ^ j)).map (fun a => a*t+1)

def W864Expected : Prop :=
  (∀ t k : ℕ, 0 < t → (6*t+1)*(12*t+1)*(18*t+1) ≠ k^4+1) ∧
  (∀ n t k : ℕ, 0 < t → (∀ p ∈ allRankExpectedFactors n t, p.Prime) →
    (allRankExpectedFactors n t).prod ≠ k^4+1)
