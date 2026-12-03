open scoped BigOperators

namespace Research.Erdos396.MersenneAlignedWindow.Guards

theorem exact_route_obstruction : ∀ (N L s : ℕ), 3 ≤ L →
    s - 1 ≤ L.factorial.factorization 2 →
    L < 2 ^ (L.factorial.factorization 2 - (s - 1)) →
    (L.factorial / 2 ^ (s - 1) *
      ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p) ∣ N + 1 →
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      (∀ p : ℕ, p.Prime → p ≤ L → ¬ p ∣ ((N + 1) / c - 1)) ∧
      ((N + 1) / c - 1) % 3 = 2 ∧
      c.Coprime ((N + 1) / c - 1) ∧ ¬ IsSquare (N + 1 - c)) ∧
    (Set.Icc 1 L).Pairwise
      (fun c d => ((N + 1) / c - 1).Coprime ((N + 1) / d - 1)) ∧
    (∀ j : ℕ, j < L → ∀ x : ℕ, N ≠ 4 * x ^ 4 + j) :=
  _root_.Research.Erdos396.MersenneAlignedWindow.exact_route_obstruction

end Research.Erdos396.MersenneAlignedWindow.Guards
