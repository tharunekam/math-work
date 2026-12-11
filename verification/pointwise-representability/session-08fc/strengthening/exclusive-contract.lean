import lemmas.SunExclusivePrimes08fc

namespace SunExclusivePrimes08fcContract

theorem exclusive_primes {h r T : ℕ} (hh : 0 < h) (ht : 0 < T)
    (screen : 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (bad : ¬ ∃ x y : ℕ, r = x ^ 2 + y ^ 2)
    (total : ∃ x y : ℕ, h * (r * T) = x ^ 2 + y ^ 2) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧
      (∀ p ∈ E, p ∈ h.primeFactors ∧ 9283 ≤ p ∧ p % 4 = 3 ∧ p ∣ r ∧ ¬ p ∣ T) ∧
      (Nat.gcd r T < 9283 → 2 ≤ E.card) ∧
      (Nat.gcd r T < 86434013 → 1 ≤ E.card) :=
  SunExclusivePrimes08fc.exclusive_primes hh ht screen bad total

theorem exclusive_obstruction_set (S : Finset ℕ) {h : ℕ} (hh : 0 < h)
    (screens : ∀ r ∈ S,
      0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (bad : ∀ r ∈ S, ¬ ∃ x y : ℕ, r = x ^ 2 + y ^ 2)
    (total : ∃ x y : ℕ, h * (∏ r ∈ S, r) = x ^ 2 + y ^ 2) :
    ∃ P : Finset ℕ, P ⊆ h.primeFactors ∧
      (∀ p ∈ P, 9283 ≤ p ∧ p % 4 = 3) ∧
      2 * (S.filter (fun r => Nat.gcd r (∏ s ∈ S.erase r, s) < 9283)).card +
        (S.filter (fun r => 9283 ≤ Nat.gcd r (∏ s ∈ S.erase r, s) ∧
          Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013)).card ≤ P.card :=
  SunExclusivePrimes08fc.exclusive_obstruction_set S hh screens bad total

theorem prime_factor_count (S : Finset ℕ) {h : ℕ} (hh : 0 < h)
    (screens : ∀ r ∈ S,
      0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (bad : ∀ r ∈ S, ¬ ∃ x y : ℕ, r = x ^ 2 + y ^ 2)
    (total : ∃ x y : ℕ, h * (∏ r ∈ S, r) = x ^ 2 + y ^ 2) :
    2 * (S.filter (fun r => Nat.gcd r (∏ s ∈ S.erase r, s) < 9283)).card +
      (S.filter (fun r => 9283 ≤ Nat.gcd r (∏ s ∈ S.erase r, s) ∧
        Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013)).card ≤ h.primeFactors.card :=
  SunExclusivePrimes08fc.prime_factor_count S hh screens bad total

theorem multiplier_progression_bound (S : Finset ℕ) {h : ℕ} (hh : 0 < h)
    (screens : ∀ r ∈ S,
      0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (bad : ∀ r ∈ S, ¬ ∃ x y : ℕ, r = x ^ 2 + y ^ 2)
    (total : ∃ x y : ℕ, h * (∏ r ∈ S, r) = x ^ 2 + y ^ 2) :
    SunSpacedProduct08fc.progressionProduct 9283 4
      (2 * (S.filter (fun r => Nat.gcd r (∏ s ∈ S.erase r, s) < 9283)).card +
        (S.filter (fun r => 9283 ≤ Nat.gcd r (∏ s ∈ S.erase r, s) ∧
          Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013)).card) ≤ h :=
  SunExclusivePrimes08fc.multiplier_progression_bound S hh screens bad total

end SunExclusivePrimes08fcContract
