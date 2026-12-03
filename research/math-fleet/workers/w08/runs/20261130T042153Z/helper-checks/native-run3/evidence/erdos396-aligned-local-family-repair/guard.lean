namespace Research.Erdos396.AlignedLocalThresholdFamily.Guards

theorem arbitrary_height : ∀ B : ℕ,
    ∃ N e : ℕ, B ≤ N ∧ 19 ≤ N ∧ B ≤ e ∧ 19 ≤ e ∧
      (2743489034562276000 : ℕ) ∣ N + 1 ∧
      (N.descFactorial 19).factorization 23 = e ∧
      N.centralBinom.factorization 23 = e ∧ 2 * N < 23 ^ (2 * e) :=
  _root_.Research.Erdos396.AlignedLocalThresholdFamily.arbitrary_height

end Research.Erdos396.AlignedLocalThresholdFamily.Guards
