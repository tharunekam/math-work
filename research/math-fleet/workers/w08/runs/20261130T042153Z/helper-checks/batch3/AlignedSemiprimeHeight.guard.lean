namespace Research.Erdos396.AlignedSemiprimeHeight.Guards

theorem depth_forces_size : ∀ {N L c p q : ℕ}, 19 ≤ L →
    (∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a) →
    1 ≤ c → c ≤ L → N + 1 = c * (p * q + 1) → q < 2 * c * p →
    L ^ 8 < N + 1 ∧ L ^ 7 ≤ p * q ∧ 4 * L ^ 2 < p :=
  _root_.Research.Erdos396.AlignedSemiprimeHeight.depth_forces_size

end Research.Erdos396.AlignedSemiprimeHeight.Guards

