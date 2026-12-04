import Mathlib

open scoped BigOperators

namespace MathFleet.W28.Erdos50

private theorem prod_pred_mod_three (s : Finset ℕ) (hs : ∀ p ∈ s, ¬3 ∣ p) :
    (∏ p ∈ s, (p - 1)) % 3 = 0 ∨ (∏ p ∈ s, (p - 1)) % 3 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpn : ¬3 ∣ p := hs p (by simp)
    have hmodp : (p - 1) % 3 = 0 ∨ (p - 1) % 3 = 1 := by omega
    have ht := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have hmul := Nat.mul_mod (p - 1) (∏ j ∈ s, (j - 1)) 3
    simp only [Finset.prod_insert hp]
    rcases hmodp with h | h <;> rcases ht with ht | ht <;>
      rw [h, ht] at hmul <;> omega

theorem squarefree_totient_mod_three (m : ℕ) (hm : Squarefree m) (h3 : ¬3 ∣ m) :
    m.totient % 3 = 0 ∨ m.totient % 3 = 1 := by
  have ht : m.totient = ∏ p ∈ m.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul m, Nat.prod_primeFactors_of_squarefree hm,
      Nat.div_self (Nat.pos_of_ne_zero hm.ne_zero), one_mul]
  rw [ht]
  exact prod_pred_mod_three m.primeFactors
    (fun _ hp hdiv => h3 (dvd_trans hdiv (Nat.dvd_of_mem_primeFactors hp)))

theorem three_quarters_defect_neg_one_iff (m : ℕ) (hm : Squarefree m) :
    (4 : ℤ) * m.totient - 3 * (m : ℤ) = -1 ↔ m = 3 := by
  constructor
  · intro he
    have hnat : 4 * m.totient + 1 = 3 * m := by omega
    by_cases h3 : 3 ∣ m
    · obtain ⟨n, rfl⟩ := h3
      have ht := Nat.totient_mul (Nat.coprime_of_squarefree_mul hm)
      rw [Nat.totient_prime Nat.prime_three] at ht
      rw [ht] at hnat
      have hle := Nat.totient_le n
      omega
    · rcases squarefree_totient_mod_three m hm h3 with h | h <;> omega
  · rintro rfl
    norm_num [Nat.totient_prime Nat.prime_three]

private theorem near_not_two_or_three (m : ℕ) (hm : Squarefree m)
    (hnear : 2 * m < 3 * m.totient) : (¬ 2 ∣ m) ∧ (¬ 3 ∣ m) := by
  constructor
  · rintro ⟨n, rfl⟩
    have ht := Nat.totient_mul (Nat.coprime_of_squarefree_mul hm)
    rw [Nat.totient_prime Nat.prime_two] at ht
    rw [ht] at hnear
    have hle := Nat.totient_le n
    omega
  · rintro ⟨n, rfl⟩
    have ht := Nat.totient_mul (Nat.coprime_of_squarefree_mul hm)
    rw [Nat.totient_prime Nat.prime_three] at ht
    rw [ht] at hnear
    have hle := Nat.totient_le n
    omega

theorem three_quarters_squarefree_defects (m : ℕ) (hm : Squarefree m) :
    ((¬ 3 ∣ m) → (m.totient % 3 = 0 ∨ m.totient % 3 = 1) ∧
      ((4 : ℤ) * m.totient - 3 * (m : ℤ)) % 3 ≠ 2) ∧
    ((4 : ℤ) * m.totient - 3 * (m : ℤ) = -1 ↔ m = 3) ∧
    (2 * m < 3 * m.totient → Odd m ∧ (¬ 3 ∣ m) ∧
      ((¬ (3 : ℤ) ∣ (4 * (m.totient : ℤ) - 3 * (m : ℤ))) →
        (4 * (m.totient : ℤ) - 3 * (m : ℤ)) % 6 = 1 ∧
        (4 * (m.totient : ℤ) - 3 * (m : ℤ) < 0 →
          4 * (m.totient : ℤ) - 3 * (m : ℤ) ≤ -5))) := by
  have hres (h3 : ¬ 3 ∣ m) : ((4 : ℤ) * m.totient - 3 * (m : ℤ)) % 3 ≠ 2 := by
    rcases squarefree_totient_mod_three m hm h3 with h | h <;> omega
  refine ⟨fun h3 => ⟨squarefree_totient_mod_three m hm h3, hres h3⟩,
    three_quarters_defect_neg_one_iff m hm, ?_⟩
  intro hnear
  obtain ⟨h2, h3⟩ := near_not_two_or_three m hm hnear
  have hodd : Odd m := ⟨m / 2, by omega⟩
  refine ⟨hodd, h3, ?_⟩
  intro hunit
  obtain ⟨s, hs⟩ := hodd
  have h := hres h3
  constructor <;> omega

end MathFleet.W28.Erdos50
