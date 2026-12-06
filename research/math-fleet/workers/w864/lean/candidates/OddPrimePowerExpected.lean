import OMAStatements.S_mse_3336724

/-- Independent signature for exclusion of every positive power of an odd prime. -/
def W864Expected : Prop :=
  ∀ (p a : ℕ), Nat.Prime p → Odd p → 0 < a →
    ¬ (3 ^ ((p ^ a) ^ 4) ≡ 1 [MOD (p ^ a) ^ 4 + 1])
