import OMAStatements.S_mse_3336724

def W864Expected : Prop :=
  ∀ t j k : ℕ, t ≠ 0 → j ≠ 0 → t * j = k ^ 4 →
    (∀ p : ℕ, p.Prime → p ∣ t → p ∣ j → p = 2 ∨ p = 3) →
    ∃ a b x : ℕ, a < 4 ∧ b < 4 ∧ 0 < x ∧ t = 2 ^ a * 3 ^ b * x ^ 4
