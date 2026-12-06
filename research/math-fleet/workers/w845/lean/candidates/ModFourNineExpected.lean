import OMAStatements.S_mo_151173

open PowerSeries OMA.S_mo_151173

/-- The products run over the eight registered factors of weights 2 through 9. -/
def W845Expected : Prop :=
  ∀ (ε : ℕ → ℕ → ℤ),
    (∀ k j, ε k j = 1 ∨ ε k j = -1) →
    (∀ k, ε k 0 = 1) →
    ∀ (target : ℕ → ℤ), target 0 = 1 →
      (∀ d : ℕ, target d ≡ PowerSeries.coeff d
        (signedFactor 1 (fun _ => (1 : ℤ)) *
          ∏ k ∈ Finset.Icc 2 9, signedFactor k (fun _ => (1 : ℤ))) [ZMOD 2]) →
      ∃! first : ℕ → ℤ,
        (∀ j, first j = 1 ∨ first j = -1) ∧ first 0 = 1 ∧
        ∀ d : ℕ, PowerSeries.coeff d
          (signedFactor 1 first * ∏ k ∈ Finset.Icc 2 9, signedFactor k (ε k)) ≡ target d [ZMOD 4]
