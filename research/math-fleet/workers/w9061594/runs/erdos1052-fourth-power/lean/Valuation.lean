import Mathlib

/-! Prime-supplier and factorization identities from @julianibarz's verified chain proof,
open-math-agents PR #176524. These lemmas will be applied after removing 41 and 7. -/
namespace E1052Fourth

open Finset
open scoped BigOperators

theorem supplier_count {r : ℕ} (hr : r.Prime) (T : Finset ℕ) :
    (T.filter (fun p => r ∣ p + 1)).card ≤ ∑ p ∈ T, (p + 1).factorization r := by
  let U := T.filter (fun p => r ∣ p + 1)
  have h : U.card ≤ ∑ p ∈ U, (p + 1).factorization r := by
    simpa using Finset.sum_le_sum (s := U) (f := fun _ => 1)
      (g := fun p => (p + 1).factorization r)
      (fun p hp => hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) (Finset.mem_filter.mp hp).2)
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _))

theorem prime_product_valuation {r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  have hz (p : ℕ) (hp : p ∈ S) (hne : r ≠ p) : p.factorization r = 0 := by
    rw [← pow_one p, (hS p hp).factorization_pow, Finsupp.single_eq_of_ne hne]
  by_cases hr : r ∈ S
  · rw [if_pos hr, ← Finset.add_sum_erase S (fun p => p.factorization r) hr,
      Finset.sum_eq_zero (fun p hp => hz p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp).symm),
      add_zero]
    exact (hS r hr).factorization_self
  · rw [if_neg hr]
    exact Finset.sum_eq_zero fun p hp => hz p hp (fun h => hr (h ▸ hp))

theorem balance_valuation {N m q j r : ℕ} {S : Finset ℕ}
    (hN : N ≠ 0) (hq : q.Prime) (hr : r ≠ 2) (hS : ∀ p ∈ S, p.Prime)
    (hbal : N * (∏ p ∈ S, (p + 1)) = 2 ^ m * q ^ j * ∏ p ∈ S, p) :
    N.factorization r + (∑ p ∈ S, (p + 1).factorization r) =
      (if r = q then j else 0) + (if r ∈ S then 1 else 0) := by
  have hS0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hP0 : (∏ p ∈ S, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have h2 : (2 : ℕ) ^ m ≠ 0 := (Nat.two_pow_pos _).ne'
  have hqj : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  have h := congrArg (fun n : ℕ => n.factorization r) hbal
  change (N * ∏ p ∈ S, (p + 1)).factorization r =
    (2 ^ m * q ^ j * ∏ p ∈ S, p).factorization r at h
  rw [Nat.factorization_mul hN hP0, Nat.factorization_mul (mul_ne_zero h2 hqj) hS0,
    Nat.factorization_mul h2 hqj] at h
  simp only [Finsupp.add_apply] at h
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p : ∀ p ∈ S, p + 1 ≠ 0),
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hr, zero_add,
    hq.factorization_pow, prime_product_valuation hS] at h
  by_cases he : r = q
  · subst r
    simpa only [if_true, if_pos rfl, Finsupp.single_eq_same] using h
  · simpa only [if_neg he, Finsupp.single_eq_of_ne he] using h

end E1052Fourth
