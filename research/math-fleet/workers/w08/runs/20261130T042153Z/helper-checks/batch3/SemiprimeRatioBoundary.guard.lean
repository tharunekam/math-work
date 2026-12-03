namespace Research.Erdos396.SemiprimeRatioBoundary.Guards

theorem larger_prime_zero_of_ratio : ∀ {c p q : ℕ},
    1 ≤ c → p.Prime → q.Prime → c < p → p < q → 2 * c * p ≤ q →
    (c * p * q + (c - 1)).centralBinom.factorization q = 0 :=
  _root_.Research.Erdos396.SemiprimeRatioBoundary.larger_prime_zero_of_ratio

end Research.Erdos396.SemiprimeRatioBoundary.Guards
