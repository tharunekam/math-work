import OMAReductions.R_oeis_a059958_R1_H2_R1
import OddSupport

namespace WilsonCRT
open Finset OMA.S_oeis_a059958

/-- A threshold witness can be written explicitly as exactly n distinct
prime divisors of its consecutive product. -/
theorem select_prime_support {n r : ℕ} (count : n ≤ (r*(r+1)).primeFactors.card) :
    ∃ S : Finset ℕ, S.card=n ∧ (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq count
  exact ⟨S,size,fun p hp => (Nat.mem_primeFactors.mp (sub hp)).1,
    (Finset.prod_dvd_prod_of_subset S _ id sub).trans (r*(r+1)).prod_primeFactors_dvd⟩

/-- Any index past the first crossing of level n+1 already has a strictly
earlier witness for n, regardless of which modulus windows it satisfies. -/
theorem earlier_of_later_crossing {n m : ℕ} (later : a (n+1) < m) :
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=n ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  obtain ⟨pos,h⟩ := Record23.least_spec (n+1)
  have lower : n ≤ ((a (n+1))*(a (n+1)+1)).primeFactors.card :=
    (Nat.le_succ n).trans h
  exact ⟨a (n+1),pos,later,select_prime_support lower⟩

/-- For every set of n primes, its product is at least n*a(n)+1, whether or
not the primes divide the product at the record. -/
theorem record_prime_product_lower {n : ℕ} (hn : 2 ≤ n) (S : Finset ℕ)
    (size : S.card=n) (prime : ∀ p ∈ S,p.Prime) :
    n*(a n)+1 ≤ ∏ p ∈ S,p := by
  obtain ⟨r,pos,bound,dvd⟩ := short_prime_product_witness hn S size prime
  have min := Record23.least_le pos (Record23.count_ge_of_prod_dvd pos S prime size dvd)
  have h := Nat.mul_le_mul_left n min
  have prodpos := Finset.prod_pos (fun p hp => (prime p hp).pos)
  omega

/-- Any choice of k odd primes gives a global upper bound on the (k+1)st
record index: k*a(k+1)+1 is at most the product of the chosen odd primes. -/
theorem record_odd_product_lower {k : ℕ} (hk : 2 ≤ k) (T : Finset ℕ)
    (size : T.card=k) (prime : ∀ p ∈ T,p.Prime) (odd : 2 ∉ T) :
    k*(a (k+1))+1 ≤ ∏ p ∈ T,p := by
  obtain ⟨r,pos,bound,card,pr,dvd⟩ := odd_support_witness hk T size prime odd
  have min := Record23.least_le pos (Record23.count_ge_of_prod_dvd pos (insert 2 T) pr card dvd)
  have h := Nat.mul_le_mul_left k min
  have prodpos := Finset.prod_pos (fun p hp => (prime p hp).pos)
  omega

/-- If a potential overshoot has no strictly earlier witness for its lower
level, it must give both of the successive record indices. -/
theorem coincident_first_crossings {n m : ℕ} (pos : 1 ≤ m)
    (overshoot : n+1 ≤ (m*(m+1)).primeFactors.card)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=n ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1)) :
    m=a n ∧ m=a (n+1) := by
  have low := Record23.least_le pos ((Nat.le_succ n).trans overshoot)
  have high := Record23.least_le pos overshoot
  have minimum := Record23.least_spec n
  have eq : m=a n := by
    by_contra ne
    have earlier : a n < m := by omega
    exact first ⟨a n,minimum.1,earlier,select_prime_support minimum.2⟩
  have mono := Record23.monotone_a (Nat.le_succ n)
  exact ⟨eq,by omega⟩

#print axioms select_prime_support
#print axioms earlier_of_later_crossing
#print axioms record_prime_product_lower
#print axioms record_odd_product_lower
#print axioms coincident_first_crossings
end WilsonCRT
