open scoped BigOperators

namespace Research.Erdos396.MersenneAlignmentDepth.Guards

theorem prime_power_depth : ∀ (N L s : ℕ),
    s - 1 ≤ L.factorial.factorization 2 →
    L < 2 ^ (L.factorial.factorization 2 - (s - 1)) →
    (L.factorial / 2 ^ (s - 1) *
      ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p) ∣ N + 1 →
    ∀ p : ℕ, p.Prime → p ≤ L →
      ∃ a : ℕ, p ^ a ∣ N + 1 ∧ L < p ^ a :=
  _root_.Research.Erdos396.MersenneAlignmentDepth.prime_power_depth

end Research.Erdos396.MersenneAlignmentDepth.Guards

