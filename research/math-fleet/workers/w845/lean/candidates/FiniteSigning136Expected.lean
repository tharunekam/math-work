import OMAStatements.S_mo_151173

open PowerSeries OMA.S_mo_151173

def W845Expected : Prop :=
  ∃ ε : ℕ → ℕ → ℤ,
    (∀ k j, ε k j = 1 ∨ ε k j = -1) ∧
    (∀ k, ε k 0 = 1) ∧
    (∀ n : ℕ, n < 137 →
      |PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 9, signedFactor k (ε k))| ≤ 1) ∧
    ∀ n : ℕ, n ≤ 145 →
      PowerSeries.coeff n
          (PowerSeries.X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (ε k)) ∈
        ({-1, 0, 1} : Set ℤ)
