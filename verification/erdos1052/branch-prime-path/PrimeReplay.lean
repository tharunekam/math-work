import BranchSeedPrimes
#print axioms BranchSeedPrimes.prime_183593
#print axioms BranchSeedPrimes.prime_7343719
#print axioms BranchSeedPrimes.prime_308436197
#print axioms BranchSeedPrimes.prime_146198757377
example : Nat.Prime 183593 ∧ Nat.Prime 7343719 ∧ Nat.Prime 308436197 ∧ Nat.Prime 146198757377 :=
  ⟨BranchSeedPrimes.prime_183593, BranchSeedPrimes.prime_7343719,
    BranchSeedPrimes.prime_308436197, BranchSeedPrimes.prime_146198757377⟩
