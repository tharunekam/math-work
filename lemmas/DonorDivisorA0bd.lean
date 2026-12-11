import DonorBalance5f75
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq

/- Divisors of odd exponents in the donor balance for Erdős 1052.
The balance and exceptional-prime lemmas are due to sess-20261209-0445-5f75.
The two private arithmetic helpers below are copied from
ResidualOddExponentSieve6070 by sess-20261209-0315-6070.
This extension is owned by the a0bd session. -/

namespace DonorDivisorA0bd

private theorem prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ihx hx
      exact ⟨p, hp, dvd_mul_of_dvd_left hd y, hm⟩
    have hy : y % 3 = 2 := by
      by_contra hn
      rw [Nat.mul_mod] at h
      rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h₁ | h₁ <;>
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h₂ | h₂ <;>
        simp [h₁, h₂] at h
    obtain ⟨p, hp, hd, hm⟩ := ihy hy
    exact ⟨p, hp, dvd_mul_of_dvd_right hd x, hm⟩

private theorem two_pow_period (k r : ℕ) :
    2^(6*k+r) % 9 = 2^r % 9 := by
  have step : Nat.ModEq 9 (2^6) 1 := by decide
  simpa only [pow_add, pow_mul, one_pow, one_mul, Nat.ModEq] using
    (step.pow k).mul_right (2^r)

/-- Every divisor of an odd exponent is either 1 modulo 6, or is 5 modulo 6
and forces the distinguished donor prime to be 2 modulo 3 and to divide the
corresponding power of two plus one. -/
theorem divisor_dichotomy
    {a q j b : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3)
    (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ∀ d : ℕ, d ∣ a →
      d % 6 = 1 ∨ (d % 6 = 5 ∧ q % 3 = 2 ∧ q ∣ 2^d+1) := by
  intro d hd
  have od : Odd d := ha.of_dvd_nat hd
  have oddmod := Nat.odd_iff.mp od
  have opts : d % 6 = 1 ∨ d % 6 = 3 ∨ d % 6 = 5 := by omega
  rcases opts with hone | hthree | hfive
  · exact Or.inl hone
  · have hd3 : 3 ∣ d := by omega
    exact False.elim
      (DonorBalance5f75.three_not_dvd_exponent S ha hq hne pr bal
        (hd3.trans hd))
  · have e : d = 6*(d/6)+5 := by omega
    have m := two_pow_period (d/6) 5
    rw [← e] at m
    let u := (2^d+1)/3
    have eu : 2^d+1 = 3*u := by dsimp [u]; omega
    have gu : u % 3 = 2 := by dsimp [u]; omega
    obtain ⟨r, hr, ru, rmod⟩ := prime_two_mod_three gu
    have uf : u ∣ 2^d+1 := eu ▸ dvd_mul_left u 3
    have rd : r ∣ 2^d+1 := ru.trans uf
    have component : 2^d+1 ∣ 2^a+1 :=
      DonorBalance5f75.odd_component_dvd ha hd
    have eq : r = q :=
      DonorBalance5f75.exceptional_prime S ha hq hne pr bal r hr rmod
        (rd.trans component)
    exact Or.inr ⟨hfive, eq ▸ rmod, eq ▸ rd⟩

/-- If the distinguished donor prime is not 2 modulo 3, every divisor of an
odd exponent in the balance is 1 modulo 6. -/
theorem donor_not_two_mod_three
    {a q j b : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3)
    (hqmod : q % 3 ≠ 2)
    (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ∀ d : ℕ, d ∣ a → d % 6 = 1 := by
  intro d hd
  rcases divisor_dichotomy S ha hq hne pr bal d hd with h | h
  · exact h
  · exact False.elim (hqmod h.2.1)

end DonorDivisorA0bd
