import Mathlib

open scoped ENNReal

def W28Expected : Prop := by
  classical
  let total := ∑' n : ℕ, ENNReal.ofReal
    (if 4 * Nat.totient n = 3 * n + 1 then
      1 / (Real.log (2 * (3 * (n : ℝ) + 1))) ^ 2 else 0)
  let primitive := ∑' n : ℕ, ENNReal.ofReal
    (if 4 * Nat.totient n = 3 * n + 1 ∧
      ¬ ∃ q : ℕ, Nat.Prime q ∧ q ∣ n ∧ 3 * n + 1 = (q - 1) ^ 2 then
      1 / (Real.log (2 * (3 * (n : ℝ) + 1))) ^ 2 else 0)
  exact primitive ≤ total ∧ total ≤ ENNReal.ofReal (25 / 16 : ℝ) * primitive ∧
    (total < ⊤ ↔ primitive < ⊤)
