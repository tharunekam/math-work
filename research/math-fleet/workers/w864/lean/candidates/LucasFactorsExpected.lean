import OMAStatements.S_mse_3336724

abbrev W864Expected : Prop :=
    (∀ (h : ℤ) (u : ℕ → ℤ), u 0 = 0 → u 1 = 1 →
      (∀ n, u (n+2) = h * u (n+1) - u n) →
      ∀ m, u (2*m+1) = (u (m+1) - u m) * (u (m+1) + u m) ∧
        u (2*(m+1)) = u (m+1) * (u (m+2) - u m)) ∧
    (∀ (g x y : ℕ), g^2 ≤ x → y ≤ g^2*x → y^7 ≤ (g*x*y)^4)
