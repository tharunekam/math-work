import OMAStatements.S_mse_3336724

def W864Expected : Prop :=
  ∀ (k p a : ℕ), Odd k → p.Prime → p ∣ k →
    ¬ (3 ^ (p ^ a) ≡ 1 [MOD k ^ 4 + 1])
