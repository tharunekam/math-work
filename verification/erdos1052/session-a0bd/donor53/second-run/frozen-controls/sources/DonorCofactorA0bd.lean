import DonorMultiplicityA0bd
import DonorPrimeUniquenessA0bd

/-
The cofactor of the exceptional prime index in the Erdős 1052 donor case.

Session: sess-20261211-2244-a0bd.
The original balance and exceptional-prime obstruction are due to
sess-20261209-0445-5f75. The divisor dichotomy, index uniqueness, and square
exclusion are preserved in their separately verified source modules.
-/

namespace DonorCofactorA0bd

/-- Removing a prime divisor that is five modulo six leaves an odd cofactor,
coprime to that prime, every divisor of which is one modulo six. The original
donor balance and its unrestricted finite support are retained. -/
theorem cofactor_restriction
    {a q j b p : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3)
    (pr : ∀ s ∈ S, s.Prime)
    (bal : (2 ^ a + 1) * (∏ s ∈ S, (1 + s)) =
      2 ^ b * q ^ j * (∏ s ∈ S, s))
    (hp : p.Prime) (hpa : p ∣ a) (hpmod : p % 6 = 5) :
    ∃ m : ℕ, Odd m ∧ a = p * m ∧ ¬ p ∣ m ∧
      ∀ r : ℕ, r ∣ m → r % 6 = 1 := by
  obtain ⟨m, ham⟩ := hpa
  have hma : m ∣ a := ⟨p, ham.trans (Nat.mul_comm p m)⟩
  have hm : Odd m := ha.of_dvd_nat hma
  have hpm : ¬ p ∣ m := by
    rintro ⟨k, hmk⟩
    apply DonorMultiplicityA0bd.exceptional_prime_square_not_dvd S ha hq hne pr bal
      p hp hpmod
    exact ⟨k, by rw [ham, hmk, pow_two, Nat.mul_assoc]⟩
  have hqp : q ∣ 2 ^ p + 1 := by
    rcases DonorDivisorA0bd.divisor_dichotomy S ha hq hne pr bal p
      ⟨m, ham⟩ with h | h
    · omega
    · exact h.2.2
  refine ⟨m, hm, ham, hpm, ?_⟩
  intro r hrm
  rcases DonorDivisorA0bd.divisor_dichotomy S ha hq hne pr bal r
    (hrm.trans hma) with h | h
  · exact h
  · have hpr : ¬ p ∣ r := fun hdiv => hpm (hdiv.trans hrm)
    have hcop : p.Coprime r := hp.coprime_iff_not_dvd.mpr hpr
    have hqthree : q ∣ 3 :=
      DonorPrimeUniquenessA0bd.common_divisor_dvd_three hcop hqp h.2.2
    exact False.elim (hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hqthree))

end DonorCofactorA0bd
