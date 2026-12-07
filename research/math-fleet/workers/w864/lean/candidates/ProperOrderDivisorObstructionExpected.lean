import OMAStatements.S_mse_3336724

def W864Expected : Prop :=
  ∀ (x a b m h : ℕ) (o : ℕ → ℕ),
    x ^ 4 + 1 = 2 * a * b → m ∣ x ^ 4 → h ∣ m → 1 < h → b ≡ 1 [MOD m] →
    (∀ p : ℕ, p.Prime → p ∣ a → p ≡ 1 [MOD o p]) →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬h ∣ o p
