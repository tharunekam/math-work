import OMAStatements.S_mo_151173

open PowerSeries OMA.S_mo_151173

def W845Expected : Prop :=
    ∀ (k r : ℕ), 0 < k → r < k →
      ∀ (e : ℕ → ℤ) (U : PowerSeries ℤ),
        (PowerSeries.mk fun n => coeff (k * n + r) (signedFactor k e * U)) =
        (PowerSeries.mk e) *
          (PowerSeries.mk fun n => coeff (k * n + r) U)
