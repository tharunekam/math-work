import OMAStatements.S_mo_151173

open PowerSeries OMA.S_mo_151173

def W845Expected : Prop :=
  ∀ (k r : ℕ), 0 < k → ∀ (u : ℕ → ℤ), 0 < r →
    signedFactor k (fun j => u (j % r)) * (1 - X ^ (k * r)) =
      PowerSeries.mk (fun m => if m < k * r ∧ k ∣ m then u (m / k) else 0)
