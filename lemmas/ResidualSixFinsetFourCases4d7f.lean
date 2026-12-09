import ResidualSixFinsetList4d7f
import ResidualSixFourCases4d7f

/-! The four stripped Euler balances for finite sets of genuine odd primes. -/

namespace ResidualEffectiveBound

theorem six_prime_finset_four_cases_iff {N k a : ℕ} {S : Finset ℕ}
    (parameters : (N = 7 ∧ k = 3) ∨ (N = 31 ∧ k = 5) ∨
                  (N = 41 ∧ k = 6) ∨ (N = 53 ∧ k = 6)) :
    sixPrimeResidual4d7f N k a S ↔
      N = 7 ∧ k = 3 ∧ a = 6 ∧ S = {3,5,13} := by
  constructor
  · intro h
    have hk : 1 ≤ k := by
      rcases parameters with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    obtain ⟨hn, hbase, ha, hprimes⟩ :=
      (six_prime_four_cases_iff parameters).mp (six_prime_list_of_finset hk h)
    have hs := congrArg (fun ps : List ℕ => ps.toFinset) hprimes
    exact ⟨hn, hbase, ha, by simpa using hs⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    unfold sixPrimeResidual4d7f
    decide

end ResidualEffectiveBound
