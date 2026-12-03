namespace Research.Erdos396.BalancedSemiprimeWindow.Guards

theorem window_dvd : ∀ {N L : ℕ}, 1 ≤ L → L ≤ N →
    (∀ r : ℕ, r.Prime → r ≤ L →
      (N.descFactorial L).factorization r ≤ N.centralBinom.factorization r) →
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ L < p ∧ p < q ∧
        N + 1 - c = c * p * q ∧
        (2 * c - 1) * (q - p) < p ∧ p < 2 * c * (q - p)) →
    N.descFactorial L ∣ N.centralBinom :=
  _root_.Research.Erdos396.BalancedSemiprimeWindow.window_dvd

end Research.Erdos396.BalancedSemiprimeWindow.Guards
