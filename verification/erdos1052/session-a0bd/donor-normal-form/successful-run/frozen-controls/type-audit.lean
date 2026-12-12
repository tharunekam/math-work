import DonorNormalFormA0bd

-- Independently stated expected types, checked using fresh compiled imports.
example {a q j b : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3)
    (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ∀ d : ℕ, d ∣ a →
      d % 6 = 1 ∨ (d % 6 = 5 ∧ q % 3 = 2 ∧ q ∣ 2^d+1) :=
  DonorDivisorA0bd.divisor_dichotomy S ha hq hne pr bal

example {a q j b : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3) (hqmod : q % 3 ≠ 2)
    (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ∀ d : ℕ, d ∣ a → d % 6 = 1 :=
  DonorDivisorA0bd.donor_not_two_mod_three S ha hq hne hqmod pr bal

example {q m n : ℕ} (hcop : m.Coprime n)
    (hm : q ∣ 2^m+1) (hn : q ∣ 2^n+1) : q ∣ 3 :=
  DonorPrimeUniquenessA0bd.common_divisor_dvd_three hcop hm hn

example {q p r : ℕ} (hq : q.Prime) (hne : q ≠ 3)
    (hp : p.Prime) (hr : r.Prime)
    (hqp : q ∣ 2^p+1) (hqr : q ∣ 2^r+1) : p = r :=
  DonorPrimeUniquenessA0bd.prime_indices_eq hq hne hp hr hqp hqr

example {a q j b p r : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3)
    (pr : ∀ s ∈ S, s.Prime)
    (bal : (2^a+1)*(∏ s ∈ S, (1+s)) = 2^b*q^j*(∏ s ∈ S, s))
    (hp : p.Prime) (hpa : p ∣ a) (hpmod : p % 6 = 5)
    (hr : r.Prime) (hra : r ∣ a) (hrmod : r % 6 = 5) : p = r :=
  DonorPrimeUniquenessA0bd.exceptional_prime_divisor_unique
    S ha hq hne pr bal hp hpa hpmod hr hra hrmod

example {x n : ℕ} (hn : Odd n) :
    ∃ Q : ℕ, (x + 1) * Q = x ^ n + 1 ∧
      (Q : ℤ) = ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i :=
  OddPowerQuotientA0bd.odd_power_factor_sum hn

example {x n : ℕ} (hn : Odd n) :
    ∃ Q : ℕ, (x + 1) * Q = x ^ n + 1 :=
  OddPowerQuotientA0bd.odd_power_factor hn

example {q x n Q : ℕ} (hn : Odd n)
    (hx : q ∣ x + 1) (hQ : (x + 1) * Q = x ^ n + 1) :
    (Q : ZMod q) = (n : ZMod q) :=
  OddPowerQuotientA0bd.quotient_cast_of_dvd hn hx hQ

example {q x n Q : ℕ} (hn : Odd n)
    (hx : q ∣ x + 1) (hQ : (x + 1) * Q = x ^ n + 1) :
    Q % q = n % q :=
  OddPowerQuotientA0bd.quotient_mod_of_dvd hn hx hQ

example {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 :=
  OddPowerQuotientA0bd.prime_two_mod_three h

example {a q j b : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3)
    (pr : ∀ s ∈ S, s.Prime)
    (bal : (2 ^ a + 1) * (∏ s ∈ S, (1 + s)) =
      2 ^ b * q ^ j * (∏ s ∈ S, s)) :
    ∀ p : ℕ, p.Prime → p % 6 = 5 → ¬ p ^ 2 ∣ a :=
  DonorMultiplicityA0bd.exceptional_prime_square_not_dvd S ha hq hne pr bal


example {q p : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hp : p.Prime) (hpodd : Odd p) (hqp : q ∣ 2 ^ p + 1) :
    orderOf (2 : ZMod q) = 2 * p :=
  DonorOrderA0bd.order_eq_twice_prime hq hq3 hp hpodd hqp

example {a q j b p : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3)
    (pr : ∀ s ∈ S, s.Prime)
    (bal : (2 ^ a + 1) * (∏ s ∈ S, (1 + s)) =
      2 ^ b * q ^ j * (∏ s ∈ S, s))
    (hp : p.Prime) (hpa : p ∣ a) (hpmod : p % 6 = 5) :
    ∃ m : ℕ, Odd m ∧ a = p * m ∧ ¬ p ∣ m ∧
      ∀ r : ℕ, r ∣ m → r % 6 = 1 :=
  DonorCofactorA0bd.cofactor_restriction S ha hq hne pr bal hp hpa hpmod

example {a q j b : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3)
    (pr : ∀ s ∈ S, s.Prime)
    (bal : (2 ^ a + 1) * (∏ s ∈ S, (1 + s)) =
      2 ^ b * q ^ j * (∏ s ∈ S, s)) :
    let d := orderOf (2 : ZMod q) / 2
    (∀ r : ℕ, r ∣ a → r % 6 = 1) ∨
      (d.Prime ∧ d % 6 = 5 ∧ orderOf (2 : ZMod q) = 2 * d ∧
        ∃ m : ℕ, Odd m ∧ a = d * m ∧ ¬ d ∣ m ∧
          ∀ r : ℕ, r ∣ m → r % 6 = 1) :=
  DonorNormalFormA0bd.odd_exponent_normal_form S ha hq hne pr bal

#check @DonorDivisorA0bd.divisor_dichotomy
#check @DonorDivisorA0bd.donor_not_two_mod_three
#check @DonorPrimeUniquenessA0bd.common_divisor_dvd_three
#check @DonorPrimeUniquenessA0bd.prime_indices_eq
#check @DonorPrimeUniquenessA0bd.exceptional_prime_divisor_unique
#check @OddPowerQuotientA0bd.odd_power_factor_sum
#check @OddPowerQuotientA0bd.odd_power_factor
#check @OddPowerQuotientA0bd.quotient_cast_of_dvd
#check @OddPowerQuotientA0bd.quotient_mod_of_dvd
#check @OddPowerQuotientA0bd.prime_two_mod_three
#check @DonorMultiplicityA0bd.exceptional_prime_square_not_dvd
#print axioms DonorBalance5f75.exceptional_prime
#print axioms DonorDivisorA0bd.divisor_dichotomy
#print axioms DonorDivisorA0bd.donor_not_two_mod_three
#print axioms DonorPrimeUniquenessA0bd.common_divisor_dvd_three
#print axioms DonorPrimeUniquenessA0bd.prime_indices_eq
#print axioms DonorPrimeUniquenessA0bd.exceptional_prime_divisor_unique
#print axioms OddPowerQuotientA0bd.odd_power_factor_sum
#print axioms OddPowerQuotientA0bd.odd_power_factor
#print axioms OddPowerQuotientA0bd.quotient_cast_of_dvd
#print axioms OddPowerQuotientA0bd.quotient_mod_of_dvd
#print axioms OddPowerQuotientA0bd.prime_two_mod_three
#print axioms DonorMultiplicityA0bd.exceptional_prime_square_not_dvd

#check @DonorOrderA0bd.order_eq_twice_prime
#check @DonorCofactorA0bd.cofactor_restriction
#check @DonorNormalFormA0bd.odd_exponent_normal_form
#print axioms DonorOrderA0bd.order_eq_twice_prime
#print axioms DonorCofactorA0bd.cofactor_restriction
#print axioms DonorNormalFormA0bd.odd_exponent_normal_form
