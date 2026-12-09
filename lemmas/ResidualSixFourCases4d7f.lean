import ResidualSixListCase7x4d7f
import ResidualSixListCase31x4d7f
import ResidualSixListCase41x4d7f
import ResidualSix53SievedCase4d7f

/-! The four fixed stripped Euler balances on at most six distinct odd primes. -/
namespace ResidualEffectiveBound

/-- The only six-slot solution at any natural exponent among the four residual
parameter pairs is the known three-prime solution. -/
theorem six_prime_four_cases_iff {N k a : Nat} {ps : List Nat}
    (parameters : (N = 7 ∧ k = 3) ∨ (N = 31 ∧ k = 5) ∨
                  (N = 41 ∧ k = 6) ∨ (N = 53 ∧ k = 6)) :
    sixPrimeListResidual4d7f N k a ps ↔
      N = 7 ∧ k = 3 ∧ a = 6 ∧ ps = [3,5,13] := by
  constructor
  · intro h
    rcases parameters with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl,(six_prime_list_7_iff a ps).mp h⟩
    · exact False.elim (no_six_prime_list_31 a ps h)
    · exact False.elim (no_six_prime_list_41 a ps h)
    · exact False.elim (no_six_prime_list_53_sieved a ps h)
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact six_list_witness_7

end ResidualEffectiveBound
#print axioms ResidualEffectiveBound.six_prime_four_cases_iff
