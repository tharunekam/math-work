namespace Research.Erdos396.AlignedSemiprimeCriterion.Guards

theorem window_dvd_iff : ∀ (N L s : ℕ) (p q : ℕ → ℕ),
    19 ≤ L → L ≤ N →
    s - 1 ≤ L.factorial.factorization 2 →
    L < 2 ^ (L.factorial.factorization 2 - (s - 1)) →
    (L.factorial / 2 ^ (s - 1) *
      ∏ r ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, r) ∣ N + 1 →
    (∀ r : ℕ, r.Prime → r ≤ L →
      (N.descFactorial L).factorization r ≤ N.centralBinom.factorization r) →
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      (p c).Prime ∧ (q c).Prime ∧ L < p c ∧ p c < q c ∧
        N + 1 - c = c * p c * q c) →
    (N.descFactorial L ∣ N.centralBinom ↔
      ∀ c : ℕ, 1 ≤ c → c ≤ L →
        q c < 2 * c * p c ∧
        p c ≤ 2 * ((c * q c) % p c) ∧
        q c ≤ 2 * ((c * p c) % q c)) :=
  _root_.Research.Erdos396.AlignedSemiprimeCriterion.window_dvd_iff

end Research.Erdos396.AlignedSemiprimeCriterion.Guards
