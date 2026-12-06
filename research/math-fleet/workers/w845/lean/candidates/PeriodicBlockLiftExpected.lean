import OMAStatements.S_mo_151173

open PowerSeries OMA.S_mo_151173

def W845Expected : Prop :=
  ∀ (period : ℕ), 0 < period →
    ∀ (ε : ℕ → ℕ → ℤ), (∀ k j, ε k j = 1 ∨ ε k j = -1) →
      (∀ k, ε k 0 = 1) →
    ∀ (Q : ℕ → PowerSeries ℤ) (T : PowerSeries ℤ),
      (∀ k ∈ Finset.Icc 1 9, signedFactor k (ε k) * (1 - X ^ period) = Q k) →
      (∏ k ∈ Finset.Icc 1 9, Q k) = T * (1 - X ^ period) ^ 8 →
      (∀ m < period, coeff m T ∈ ({-1, 0, 1} : Set ℤ)) →
      (∀ m, period ≤ m → coeff m T = 0) →
      ∃ signs : ℕ → ℕ → ℤ, (∀ k j, signs k j = 1 ∨ signs k j = -1) ∧
      (∀ k, signs k 0 = 1) ∧ ∀ m : ℕ,
        coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (signs k)) ∈
          ({-1, 0, 1} : Set ℤ)
