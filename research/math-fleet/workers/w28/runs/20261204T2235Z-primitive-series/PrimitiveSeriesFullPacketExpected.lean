import Mathlib

def W28ComponentExpected : Prop :=
  (
    ∀ (child factor : ℕ), Nat.Prime factor → (
        (4 * Nat.totient child = 3 * child + 1 ∧ factor ∣ child ∧
          3 * child + 1 = (factor - 1) ^ 2) ↔
        ∃! parent : ℕ, 4 * Nat.totient parent = 3 * parent + 1 ∧
          factor = 3 * parent + 2 ∧ child = parent * factor)
  ) ∧
  (
    ∀ X : ℝ, 4 ≤ X →
        Summable (fun j : ℕ => 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ∧
          (∑' j : ℕ, 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ≤
            (25 / 16 : ℝ) * (1 / (Real.log (2 * X)) ^ 2)
  )


open scoped ENNReal

def W28PrimitiveExpected : Prop := by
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

def W28Expected : Prop := W28ComponentExpected ∧ W28PrimitiveExpected
