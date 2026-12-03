namespace Research.Erdos396.AlignedWindow.Guards

theorem obstruction : ∀ (N L : ℕ) (r : ℕ → ℕ), 3 ≤ L →
    (∀ c : ℕ, 1 ≤ c → c ≤ L → N + 1 = c * (r c + 1)) →
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) →
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      (∀ p : ℕ, p.Prime → p ≤ L → ¬ p ∣ r c) ∧
      r c % 3 = 2 ∧ c.Coprime (r c) ∧ ¬ IsSquare (N + 1 - c)) ∧
    (Set.Icc 1 L).Pairwise (fun c d => (r c).Coprime (r d)) :=
  _root_.Research.Erdos396.AlignedWindow.obstruction

theorem not_translated_fourth_power : ∀ (N L : ℕ) (r : ℕ → ℕ), 3 ≤ L →
    (∀ c : ℕ, 1 ≤ c → c ≤ L → N + 1 = c * (r c + 1)) →
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) →
    ∀ j : ℕ, j < L → ∀ x : ℕ, N ≠ 4 * x ^ 4 + j :=
  _root_.Research.Erdos396.AlignedWindow.not_translated_fourth_power

end Research.Erdos396.AlignedWindow.Guards
