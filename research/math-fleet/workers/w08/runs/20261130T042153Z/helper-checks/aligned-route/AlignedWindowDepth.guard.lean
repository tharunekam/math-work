namespace Research.Erdos396.AlignedWindowDepth.Guards

theorem normalized_alignment : ∀ (N L : ℕ), 3 ≤ L →
    (∀ p : ℕ, p.Prime → p ≤ L →
      ∃ a : ℕ, p ^ a ∣ N + 1 ∧ L < p ^ a) →
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      N + 1 = c * ((N + 1) / c - 1 + 1)) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) :=
  _root_.Research.Erdos396.AlignedWindowDepth.normalized_alignment

end Research.Erdos396.AlignedWindowDepth.Guards
