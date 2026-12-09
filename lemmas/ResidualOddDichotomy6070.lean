import ResidualLargePrime6070
import ResidualOdd169Sq6070
import ResidualOdd361Sq6070

/-! For an unrestricted odd exponent in the residual balance, either the
exponent is one of four specific integers, or it has a prime factor at
least 139 congruent to 1 modulo 6. -/

namespace ResidualOddChains6070

theorem residual_prime_at_least_139 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) (large : 127 < a) :
    ∃ p : ℕ, p.Prime ∧ 139 ≤ p ∧ p % 6 = 1 ∧ p ∣ a := by
  obtain ⟨p, pp, ub, pa⟩ := residual_large_prime S ha large hq avoid pr supply bal
    (index_169_excluded S ha hq avoid pr supply bal)
    (index_361_excluded S ha hq avoid pr supply bal)
  have resid := ResidualOddExponentSieve6070.divisor_one_mod_six S ha hq avoid pr supply bal p pa
  have n133 : p ≠ 133 := fun e => (by decide : ¬ Nat.Prime 133) (e ▸ pp)
  exact ⟨p, pp, by omega, resid, pa⟩

theorem residual_odd_dichotomy {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    a = 1 ∨ a = 7 ∨ a = 13 ∨ a = 19 ∨
      ∃ p : ℕ, p.Prime ∧ 139 ≤ p ∧ p % 6 = 1 ∧ p ∣ a := by
  by_cases small : a ≤ 127
  · rcases sharp_divisors_through_127 S ha hq avoid pr supply bal (dvd_refl a) small with
      h | h | h | h <;> simp [h]
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (residual_prime_at_least_139 S ha hq avoid pr supply bal (by omega)))))

end ResidualOddChains6070
