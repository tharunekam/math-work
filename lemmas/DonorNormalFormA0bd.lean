import DonorOrderA0bd
import DonorCofactorA0bd
import Mathlib.Tactic.Push

/- A fixed-order normal form for the odd-exponent donor balance.
Session: sess-20261211-2244-a0bd.
This combines the donor balance due to session 5f75, the attributed
prime-residue helper of session 6070, and the proved a0bd divisor,
uniqueness and multiplicity restrictions. No finite support bound is used.
-/

namespace DonorNormalFormA0bd

/-- Either every divisor of the exponent is one modulo six, or its unique
exceptional prime factor is the fixed half-order determined by the donor.
Removing that factor leaves only divisors that are one modulo six. -/
theorem odd_exponent_normal_form
    {a q j b : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3)
    (pr : ∀ s ∈ S, s.Prime)
    (bal : (2 ^ a + 1) * (∏ s ∈ S, (1 + s)) =
      2 ^ b * q ^ j * (∏ s ∈ S, s)) :
    let d := orderOf (2 : ZMod q) / 2
    (∀ r : ℕ, r ∣ a → r % 6 = 1) ∨
      (d.Prime ∧ d % 6 = 5 ∧ orderOf (2 : ZMod q) = 2 * d ∧
        ∃ m : ℕ, Odd m ∧ a = d * m ∧ ¬ d ∣ m ∧
          ∀ r : ℕ, r ∣ m → r % 6 = 1) := by
  classical
  dsimp only
  by_cases hall : ∀ r : ℕ, r ∣ a → r % 6 = 1
  · exact Or.inl hall
  push Not at hall
  obtain ⟨r, hra, hrbad⟩ := hall
  have hrmod : r % 6 = 5 := by
    rcases DonorDivisorA0bd.divisor_dichotomy S ha hq hne pr bal r hra with h | h
    · exact False.elim (hrbad h)
    · exact h.1
  obtain ⟨p, hp, hpr, hpmod3⟩ :=
    OddPowerQuotientA0bd.prime_two_mod_three (n := r) (by omega)
  have hpa : p ∣ a := hpr.trans hra
  have hpodd : Odd p := ha.of_dvd_nat hpa
  have hpmod6 : p % 6 = 5 := by
    have hodd := Nat.odd_iff.mp hpodd
    omega
  have hqcomponent : q ∣ 2 ^ p + 1 := by
    rcases DonorDivisorA0bd.divisor_dichotomy S ha hq hne pr bal p hpa with h | h
    · omega
    · exact h.2.2
  have horder : orderOf (2 : ZMod q) = 2 * p :=
    DonorOrderA0bd.order_eq_twice_prime hq hne hp hpodd hqcomponent
  have hd : orderOf (2 : ZMod q) / 2 = p := by omega
  have hcofactor := DonorCofactorA0bd.cofactor_restriction
    S ha hq hne pr bal hp hpa hpmod6
  apply Or.inr
  rw [hd]
  exact ⟨hp, hpmod6, horder, hcofactor⟩

end DonorNormalFormA0bd
