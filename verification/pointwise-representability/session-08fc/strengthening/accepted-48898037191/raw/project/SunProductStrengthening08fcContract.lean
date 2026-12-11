import lemmas.SunProductNormA62e
import lemmas.SunSpacedProduct08fc
import lemmas.SunRowNorm08fc
import lemmas.SunExclusivePrimes08fc

/-! Exact contracts for the Sun product strengthening. -/

/-
# Independent contracts for the residual product criterion
-/
namespace SunProductNormA62eContract

private def Good (r : ℕ) : Prop :=
  0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
    ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r

theorem charge {h r T : ℕ} (hh : 0 < h) (ht : 0 < T) (screen : Good r)
    (bad : ¬ ∃ x y : ℕ, r = x^2 + y^2)
    (total : ∃ x y : ℕ, h * (r * T) = x^2 + y^2) :
    ∃ e : ℕ, e ∣ h ∧ e ∣ r ∧ Nat.Coprime e T ∧ 86434013 ≤ e * Nat.gcd r T :=
  SunProductNormA62e.charge hh ht screen bad total

theorem product_norm (S : Finset ℕ) {h : ℕ} (hh : 0 < h) (hs : ∀ r ∈ S, Good r)
    (total : ∃ x y : ℕ, h * (∏ r ∈ S, r) = x^2 + y^2)
    (small : h * (∏ r ∈ S, Nat.gcd r (∏ s ∈ S.erase r, s)) < 86434013 ^ S.card) :
    ∃ r ∈ S, ∃ x y : ℕ, r = x^2 + y^2 :=
  SunProductNormA62e.product_norm S hh hs total small

end SunProductNormA62eContract


/-
# Independent arithmetic contracts for the exclusive-prime product bound
-/

namespace SunSpacedProduct08fcContract

open SunSpacedProduct08fc (progressionProduct)

theorem progression_pos {start : Nat} (step count : Nat) (hs : 0 < start) :
    0 < progressionProduct start step count :=
  SunSpacedProduct08fc.progression_pos step count hs

theorem progression_mono_count {start step m n : Nat} (hs : 0 < start)
    (hmn : m ≤ n) : progressionProduct start step m ≤ progressionProduct start step n :=
  SunSpacedProduct08fc.progression_mono_count hs hmn

theorem progression_le_prod (xs : List Nat) {start step : Nat}
    (lower : ∀ x ∈ xs, start ≤ x)
    (spaced : xs.Pairwise (fun x y => x + step ≤ y)) :
    progressionProduct start step xs.length ≤ xs.prod :=
  SunSpacedProduct08fc.progression_le_prod xs lower spaced

theorem gap_four {x y : Nat} (lt : x < y) (same : x % 4 = y % 4) : x + 4 ≤ y :=
  SunSpacedProduct08fc.gap_four lt same

theorem inert_progression_le_prod (xs : List Nat)
    (lower : ∀ x ∈ xs, 9283 ≤ x)
    (inert : ∀ x ∈ xs, x % 4 = 3)
    (ordered : xs.Pairwise (fun x y => x < y)) :
    progressionProduct 9283 4 xs.length ≤ xs.prod :=
  SunSpacedProduct08fc.inert_progression_le_prod xs lower inert ordered

theorem multiplier_lower_bound (xs : List Nat) {h k : Nat}
    (hh : 0 < h) (count : k ≤ xs.length)
    (lower : ∀ x ∈ xs, 9283 ≤ x)
    (inert : ∀ x ∈ xs, x % 4 = 3)
    (ordered : xs.Pairwise (fun x y => x < y)) (divides : xs.prod ∣ h) :
    progressionProduct 9283 4 k ≤ h :=
  SunSpacedProduct08fc.multiplier_lower_bound xs hh count lower inert ordered divides

end SunSpacedProduct08fcContract


namespace SunRowNorm08fcContract

theorem norm_of_small_shared_factor {h r T : ℕ} (hh : 0 < h) (ht : 0 < T)
    (screen : 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (total : ∃ x y : ℕ, h * (r * T) = x ^ 2 + y ^ 2)
    (small : h * Nat.gcd r T < 86434013) : ∃ x y : ℕ, r = x ^ 2 + y ^ 2 :=
  SunRowNorm08fc.norm_of_small_shared_factor hh ht screen total small

theorem norm_of_product_norm {r T : ℕ} (ht : 0 < T)
    (screen : 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (total : ∃ x y : ℕ, r * T = x ^ 2 + y ^ 2)
    (small : Nat.gcd r T < 86434013) : ∃ x y : ℕ, r = x ^ 2 + y ^ 2 :=
  SunRowNorm08fc.norm_of_product_norm ht screen total small

theorem member_norm_of_small_shared_factor (S : Finset ℕ) {h r : ℕ}
    (hr : r ∈ S) (hh : 0 < h)
    (screen : 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (positive : ∀ s ∈ S.erase r, 0 < s)
    (total : ∃ x y : ℕ, h * (∏ s ∈ S, s) = x ^ 2 + y ^ 2)
    (small : h * Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013) :
    ∃ x y : ℕ, r = x ^ 2 + y ^ 2 :=
  SunRowNorm08fc.member_norm_of_small_shared_factor S hr hh screen positive total small

theorem all_norm_of_small_shared_factors (S : Finset ℕ) {h : ℕ} (hh : 0 < h)
    (screens : ∀ r ∈ S,
      0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (total : ∃ x y : ℕ, h * (∏ r ∈ S, r) = x ^ 2 + y ^ 2)
    (small : ∀ r ∈ S, h * Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013) :
    ∀ r ∈ S, ∃ x y : ℕ, r = x ^ 2 + y ^ 2 :=
  SunRowNorm08fc.all_norm_of_small_shared_factors S hh screens total small

end SunRowNorm08fcContract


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
