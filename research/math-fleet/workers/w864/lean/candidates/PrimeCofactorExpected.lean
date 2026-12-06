import OMAStatements.S_mse_3336724

abbrev W864Expected : Prop :=
  ∀ (k t q : ℕ), 0 < k → 0 < t → q.Prime → k^4+1=q*t →
      3^(k^4) ≡ 1 [MOD k^4+1] → 3^(t-1) ≡ 1 [MOD q]
