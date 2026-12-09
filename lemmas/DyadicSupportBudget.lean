import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The exact power of two on the right bounds the number of odd-prime factors
that can contribute even successors on the left. -/

namespace SevenBudget

private theorem le_of_pow_dvd_odd_mul (m n x : ℕ) (hx : Odd x)
    (h : 2 ^ m ∣ 2 ^ n * x) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases n with
    | zero =>
      have ht : 2 ∣ 2 ^ (m + 1) := by
        rw [pow_succ]
        exact dvd_mul_left _ _
      have impossible := ht.trans h
      simp only [pow_zero, one_mul] at impossible
      obtain ⟨a, ha⟩ := hx
      omega
    | succ n =>
      apply Nat.succ_le_succ
      apply ih
      rw [pow_succ', pow_succ', Nat.mul_assoc] at h
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h

/-- An arbitrary odd base leaves exactly `k₀` factors of two on the right.
Each support prime contributes at least one; seven contributes three. -/
theorem dyadic_support_bound (T : Finset ℕ) (q k j k₀ : ℕ) (hq : Odd q)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ p ≠ 2)
    (balance : q ^ j * ((1 + q ^ k) * ∏ p ∈ T, (1 + p)) =
      2 ^ k₀ * q ^ k * ∏ p ∈ T, p) :
    T.card + 1 ≤ k₀ ∧ (7 ∈ T → (T.erase 7).card + 4 ≤ k₀) := by
  have odd_mem (p : ℕ) (hp : p ∈ T) : Odd p := (hT p hp).1.odd_of_ne_two (hT p hp).2
  have support (U : Finset ℕ) (sub : U ⊆ T) : 2 ^ U.card ∣ ∏ p ∈ U, (1 + p) := by
    have even_mem (p : ℕ) (hp : p ∈ U) : 2 ∣ 1 + p := by
      obtain ⟨a, ha⟩ := odd_mem p (sub hp)
      omega
    simpa using Finset.prod_dvd_prod_of_dvd (s := U) (fun _ : ℕ => 2) (fun p => 1+p) even_mem
  have core : 2 ∣ 1 + q ^ k := by
    obtain ⟨a, ha⟩ := hq.pow (n := k)
    omega
  have odd_product : Odd (∏ p ∈ T, p) :=
    Finset.prod_induction (fun x : ℕ => x) (fun x : ℕ => Odd x)
      (fun _ _ ha hb => ha.mul hb) odd_one odd_mem
  have bound (n : ℕ) (hs : 2 ^ n ∣ ∏ p ∈ T, (1 + p)) : n + 1 ≤ k₀ := by
    have hc : 2 ^ (n + 1) ∣ (1 + q ^ k) * ∏ p ∈ T, (1 + p) := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul core hs
    have whole := dvd_mul_of_dvd_right hc (q ^ j)
    rw [balance, Nat.mul_assoc] at whole
    exact le_of_pow_dvd_odd_mul _ _ _ (hq.pow.mul odd_product) whole
  refine ⟨bound _ (support T (fun _ h => h)), ?_⟩
  intro hseven
  apply bound ((T.erase 7).card + 3)
  have he := support (T.erase 7) (Finset.erase_subset _ _)
  rw [pow_add, Nat.mul_comm (2 ^ (T.erase 7).card), ← Finset.mul_prod_erase T (fun p => 1 + p) hseven]
  exact Nat.mul_dvd_mul_left 8 he

end SevenBudget
