namespace Research.Erdos396.SemiprimeCarry.Guards

theorem balanced_pair_payment : ∀ {c p q : ℕ},
    1 ≤ c → p.Prime → q.Prime → c < p → p < q →
    (2 * c - 1) * (q - p) < p → p < 2 * c * (q - p) →
    1 ≤ (c * p * q + (c - 1)).centralBinom.factorization p ∧
    1 ≤ (c * p * q + (c - 1)).centralBinom.factorization q :=
  _root_.Research.Erdos396.SemiprimeCarry.balanced_pair_payment

end Research.Erdos396.SemiprimeCarry.Guards
