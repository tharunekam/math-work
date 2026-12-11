import DonorPrimeUniquenessA0bd

-- Independent expected types, checked after importing the compiled objects.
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

#check @DonorDivisorA0bd.divisor_dichotomy
#check @DonorDivisorA0bd.donor_not_two_mod_three
#check @DonorPrimeUniquenessA0bd.common_divisor_dvd_three
#check @DonorPrimeUniquenessA0bd.prime_indices_eq
#check @DonorPrimeUniquenessA0bd.exceptional_prime_divisor_unique
#print axioms DonorBalance5f75.exceptional_prime
#print axioms DonorDivisorA0bd.divisor_dichotomy
#print axioms DonorDivisorA0bd.donor_not_two_mod_three
#print axioms DonorPrimeUniquenessA0bd.common_divisor_dvd_three
#print axioms DonorPrimeUniquenessA0bd.prime_indices_eq
#print axioms DonorPrimeUniquenessA0bd.exceptional_prime_divisor_unique
