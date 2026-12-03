theorem MathFleetW03Guard.sum_odd_primes_gt (n : ℕ) (hn : 5 ≤ n) :
    n < ∑ p ∈ (_root_.Finset.range (n + 1)).filter
      (fun p => _root_.Nat.Prime p ∧ p ≠ 2), p :=
  _root_.A086811Review.sum_odd_primes_gt n hn

theorem MathFleetW03Guard.sum_distinct_prime_divisors_le (S : _root_.Finset ℕ) (a : ℕ) (ha : 0 < a)
    (hS : ∀ p ∈ S, _root_.Nat.Prime p ∧ p ∣ a) :
    (∑ p ∈ S, p) ≤ a :=
  _root_.A086811Review.sum_distinct_prime_divisors_le S a ha hS

theorem MathFleetW03Guard.exists_odd_prime_not_dvd_parts {ι : Type*} (s : _root_.Finset ι) (a : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < a i) (hn : 5 ≤ ∑ i ∈ s, a i) :
    ∃ p : ℕ, _root_.Nat.Prime p ∧ _root_.Odd p ∧ p ≤ (∑ i ∈ s, a i) ∧
      ∀ i ∈ s, ¬ p ∣ a i :=
  _root_.A086811Review.exists_odd_prime_not_dvd_parts s a hpos hn
