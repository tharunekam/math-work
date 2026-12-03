namespace Research.Erdos396.AlignedPrimePowerExclusion.Guards

theorem no_normalized_prime_power : ∀ {N L c p e : ℕ},
    19 ≤ L → L ≤ N →
    (∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a) →
    1 ≤ c → c ≤ L → p.Prime → L < p →
    N + 1 - c = c * p ^ e →
    ¬ N.descFactorial L ∣ N.centralBinom :=
  _root_.Research.Erdos396.AlignedPrimePowerExclusion.no_normalized_prime_power

end Research.Erdos396.AlignedPrimePowerExclusion.Guards
