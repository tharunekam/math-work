import OMAStatements.S_mo_259626

open OMA.S_mo_259626

noncomputable def W28Expected : Prop := by
  classical
  exact ∀ (k R q : ℕ), 0 < k → 0 < q → ∀ (a b : Fin k → Fin q),
    |(((ball k R).filter (fun u => ∀ i, u i % (q : ℤ) = (a i : ℤ))).card : ℤ) -
      (((ball k R).filter (fun u => ∀ i, u i % (q : ℤ) = (b i : ℤ))).card : ℤ)| ≤
      (k : ℤ) * ((q : ℤ)-1) * (2*(R : ℤ)+1)^(k-1)
