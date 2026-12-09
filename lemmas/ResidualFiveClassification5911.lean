import ResidualFivePrimes5911
import ResidualFiveCase415911
import ResidualFiveCase535911
import ResidualFiveCase315911
import ResidualFiveCase75911

/-! Complete classifications of the four five-prime stripped Euler balances. -/

namespace ResidualEffectiveBound

theorem no_five_prime_residual_41 (a : ℕ) (S : Finset ℕ) : ¬ fivePrimeResidual5911 41 6 a S := by
  intro h
  simpa [five_range_41] using five_prime_residual_mem (by decide) h

theorem no_five_prime_residual_53 (a : ℕ) (S : Finset ℕ) : ¬ fivePrimeResidual5911 53 6 a S := by
  intro h
  simpa [five_range_53] using five_prime_residual_mem (by decide) h

theorem no_five_prime_residual_31 (a : ℕ) (S : Finset ℕ) : ¬ fivePrimeResidual5911 31 5 a S := by
  intro h
  simpa [five_range_31] using five_prime_residual_mem (by decide) h

theorem five_prime_residual_7_iff (a : ℕ) (S : Finset ℕ) :
    fivePrimeResidual5911 7 3 a S ↔ a = 6 ∧ S = {3, 5, 13} := by
  constructor
  · intro h
    have hm := five_prime_residual_mem (by decide) h
    rw [five_range_7, List.mem_singleton] at hm
    have ends := congrArg Prod.fst hm
    have factors := congrArg (fun x : ℕ × List ℕ => x.2.toFinset) hm
    exact ⟨ends, by simpa using factors⟩
  · rintro ⟨rfl, rfl⟩
    unfold fivePrimeResidual5911
    decide

end ResidualEffectiveBound
