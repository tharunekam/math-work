namespace Research.Erdos396.SemiprimeExactValuation.Guards

theorem pair_classification : ∀ {c p q : ℕ}, 1 ≤ c →
    p.Prime → q.Prime → 4 * c ^ 2 < p → p < q → q < 2 * c * p →
    (c * p * q + (c - 1)).centralBinom.factorization p =
        (2 * ((c * q) % p)) / p ∧
    (c * p * q + (c - 1)).centralBinom.factorization q =
        (2 * ((c * p) % q)) / q ∧
    ((1 ≤ (c * p * q + (c - 1)).centralBinom.factorization p ∧
      1 ≤ (c * p * q + (c - 1)).centralBinom.factorization q) ↔
      (p ≤ 2 * ((c * q) % p) ∧ q ≤ 2 * ((c * p) % q))) :=
  _root_.Research.Erdos396.SemiprimeExactValuation.pair_classification

end Research.Erdos396.SemiprimeExactValuation.Guards
