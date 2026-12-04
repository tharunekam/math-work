import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Binary budget for the full prime-power balance of a unitary perfect number.
This is a helper theorem; it does not bound the binary exponent.
-/

namespace UnitaryPerfectResearch

open Finset

theorem two_pow_card_dvd_successor_prod (s : Finset ℕ)
    (hodd : ∀ q ∈ s, Odd q) :
    2 ^ s.card ∣ ∏ q ∈ s, (q + 1) := by
  have h := Finset.prod_dvd_prod_of_dvd (s := s) (fun _ : ℕ => 2)
    (fun q => q + 1) (fun q hq => by
      obtain ⟨k, hk⟩ := hodd q hq
      exact ⟨k + 1, by omega⟩)
  simpa using h

theorem component_count_le_binary_budget (s : Finset ℕ) (a : ℕ)
    (hodd : ∀ q ∈ s, Odd q)
    (hbalance : (2 ^ a + 1) * (∏ q ∈ s, (q + 1)) =
      2 ^ (a + 1) * ∏ q ∈ s, q) :
    s.card ≤ a + 1 := by
  have hdiv : 2 ^ s.card ∣ 2 ^ (a + 1) * ∏ q ∈ s, q := by
    rw [← hbalance]
    exact dvd_mul_of_dvd_right (two_pow_card_dvd_successor_prod s hodd) _
  have hcop : (2 ^ s.card).Coprime (∏ q ∈ s, q) := by
    apply Nat.Coprime.pow_left
    exact Nat.coprime_prod_right_iff.mpr fun q hq => (hodd q hq).coprime_two_left
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp
    (hcop.dvd_mul_right.mp hdiv)

theorem binary_successor_dvd_odd_product (s : Finset ℕ) (a : ℕ)
    (ha : 0 < a)
    (hbalance : (2 ^ a + 1) * (∏ q ∈ s, (q + 1)) =
      2 ^ (a + 1) * ∏ q ∈ s, q) :
    2 ^ a + 1 ∣ ∏ q ∈ s, q := by
  have hdiv : 2 ^ a + 1 ∣ 2 ^ (a + 1) * ∏ q ∈ s, q := by
    rw [← hbalance]
    exact dvd_mul_right _ _
  have hodd : Odd (2 ^ a + 1) := by
    have heven : Even (2 ^ a) := by
      apply even_iff_two_dvd.mpr
      exact dvd_pow_self 2 (Nat.ne_of_gt ha)
    exact heven.add_odd (by decide : Odd (1 : ℕ))
  exact (hodd.coprime_two_right.pow_right (a + 1)).dvd_mul_left.mp hdiv

end UnitaryPerfectResearch

#print axioms UnitaryPerfectResearch.two_pow_card_dvd_successor_prod
#print axioms UnitaryPerfectResearch.component_count_le_binary_budget
#print axioms UnitaryPerfectResearch.binary_successor_dvd_odd_product
