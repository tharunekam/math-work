import OMAStatements.S_mo_259626

def W28Expected : Prop :=
  (∀ (k R q : ℕ), 0 < k → 0 < q → ∀ a b : Fin k → Fin q,
    |(((OMA.S_mo_259626.ball k R).filter (fun u => ∀ i, u i % (q : ℤ) = (a i : ℤ))).card : ℤ) -
      (((OMA.S_mo_259626.ball k R).filter (fun u => ∀ i, u i % (q : ℤ) = (b i : ℤ))).card : ℤ)| ≤
      (k : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ (k - 1)) →
  OMA.S_mo_259626.LocalBound
