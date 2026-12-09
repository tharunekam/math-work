import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A two-adic bound for the odd-prime support in the outer balance identity. -/

namespace SevenBudget

/-- The balance has four factors of two on the right. One is already used by
`1 + 11^k`. The factor `1 + 7` uses all three remaining factors of two. -/
theorem support_bound (T : Finset ℕ) (k : ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ p ≠ 2)
    (balance : 11 * ((1 + 11 ^ k) * ∏ p ∈ T, (1 + p)) =
      16 * 11 ^ k * ∏ p ∈ T, p) :
    T.card ≤ 3 ∧ (7 ∈ T → T = {7}) := by
  have odd_mem (p : ℕ) (hp : p ∈ T) : Odd p := (hT p hp).1.odd_of_ne_two (hT p hp).2
  have two_mem (p : ℕ) (hp : p ∈ T) : 2 ∣ 1 + p := by
    obtain ⟨b, hb⟩ := odd_mem p hp
    omega
  have eleven : Odd (11 : ℕ) := ⟨5, rfl⟩
  have core : 2 ∣ 1 + 11 ^ k := by
    obtain ⟨b, hb⟩ := eleven.pow (n := k)
    omega
  have product : Odd (∏ p ∈ T, p) :=
    Finset.prod_induction (fun x : ℕ => x) (fun x : ℕ => Odd x) (fun _ _ ha hb => ha.mul hb) odd_one odd_mem
  have rhsOdd : Odd (11 ^ k * ∏ p ∈ T, p) := eleven.pow.mul product
  have budget : ¬ 16 ∣ ∏ p ∈ T, (1 + p) := by
    intro over
    have even32 : 32 ∣ (1 + 11 ^ k) * ∏ p ∈ T, (1 + p) := Nat.mul_dvd_mul core over
    have h : 32 ∣ 11 * ((1 + 11 ^ k) * ∏ p ∈ T, (1 + p)) := dvd_mul_of_dvd_right even32 11
    rw [balance, Nat.mul_assoc] at h
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := rhsOdd
    omega
  constructor
  · by_contra many
    have units : 2 ^ T.card ∣ ∏ p ∈ T, (1 + p) := by
      simpa using Finset.prod_dvd_prod_of_dvd (s := T) (fun _ : ℕ => 2) (fun p => 1 + p) two_mem
    have enough : 2 ^ 4 ∣ 2 ^ T.card := pow_dvd_pow 2 (by omega)
    exact budget (enough.trans units)
  · intro hseven
    ext q
    simp only [Finset.mem_singleton]
    constructor
    · intro hq
      by_contra hne
      have sub : ({7, q} : Finset ℕ) ⊆ T := by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hseven hq
      have factor : 8 * (1 + q) ∣ ∏ p ∈ T, (1 + p) := by
        simpa [Ne.symm hne] using
          Finset.prod_dvd_prod_of_subset ({7, q} : Finset ℕ) T (fun p => 1 + p) sub
      exact budget ((Nat.mul_dvd_mul_left 8 (two_mem q hq)).trans factor)
    · rintro rfl
      exact hseven


/-- Seven cannot occur: the only possible support containing it forces
`3 * 11^k = 11`. -/
theorem seven_not_mem (T : Finset ℕ) (k : ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ p ≠ 2)
    (balance : 11 * ((1 + 11 ^ k) * ∏ p ∈ T, (1 + p)) =
      16 * 11 ^ k * ∏ p ∈ T, p) : 7 ∉ T := by
  intro hseven
  have one := (support_bound T k hT balance).2 hseven
  rw [one] at balance
  simp only [Finset.prod_singleton] at balance
  omega

end SevenBudget
