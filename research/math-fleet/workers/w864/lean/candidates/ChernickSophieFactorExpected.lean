import OMAStatements.S_mse_3336724

def W864Expected : Prop :=
  ∀ n x a b : ℕ, 0 < x → a < 4 → b < 4 →
    (2 * n + 1 + a + 3 * b) % 4 = 0 → (2 * n + 3 + a) % 4 = 0 →
    ¬ Nat.Prime (18 * 2 ^ (n % 4) * (2 ^ n * (2 ^ a * 3 ^ b) * x ^ 4) + 1)
