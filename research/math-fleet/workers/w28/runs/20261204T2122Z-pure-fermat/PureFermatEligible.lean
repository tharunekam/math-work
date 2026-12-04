import Mathlib

open Finset
open scoped BigOperators

namespace MathFleet.W28.Erdos50

private def fermatFactor (i : ℕ) := Nat.fermatNumber (i + 1)

private theorem prefix_identity (n : ℕ) :
    3 * (∏ i ∈ range n, fermatFactor i) + 2 = fermatFactor n ∧
    4 * (∏ i ∈ range n, (fermatFactor i - 1)) + 1 = fermatFactor n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hn, ht⟩ := ih
    have hrec : fermatFactor (n + 1) = (fermatFactor n - 1)^2 + 1 :=
      Nat.fermatNumber_succ (n + 1)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, hrec]
    constructor
    · have hz : fermatFactor n - 1 = 3 * (∏ i ∈ range n, fermatFactor i) + 1 := by omega
      rw [hz, ← hn]
      ring
    · have hz : fermatFactor n - 1 = 4 * (∏ i ∈ range n, (fermatFactor i - 1)) := by omega
      rw [hz]
      ring

private theorem inside_prefix (s : Finset ℕ)
    (hs : ∀ x ∈ s, ∃ i, x = fermatFactor i) :
    ∃ N, s ⊆ (range N).image fermatFactor := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hp ih =>
    obtain ⟨i, rfl⟩ := hs p (by simp)
    obtain ⟨N, hN⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    refine ⟨N+i+1, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hN hy)
      have := Finset.mem_range.mp hj
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩

private theorem formal_product_positive (s : Finset ℕ)
    (hs : ∀ x ∈ s, ∃ i, x = fermatFactor i) :
    3 * (∏ x ∈ s, x) < 4 * (∏ x ∈ s, (x-1)) := by
  obtain ⟨N, hsub⟩ := inside_prefix s hs
  let t := (range N).image fermatFactor
  change s ⊆ t at hsub
  have hinj : Function.Injective fermatFactor := by
    intro i j h
    have hij := Nat.fermatNumber_injective h
    change i+1 = j+1 at hij
    omega
  have hfull : 3 * (∏ x ∈ t, x) < 4 * (∏ x ∈ t, (x-1)) := by
    dsimp only [t]
    rw [Finset.prod_image (f := fun x : ℕ => x) hinj.injOn,
      Finset.prod_image (f := fun x : ℕ => x-1) hinj.injOn]
    obtain ⟨hn, ht⟩ := prefix_identity N
    omega
  by_contra! hbad
  have hdiff : (∏ x ∈ t \ s, (x-1)) ≤ (∏ x ∈ t \ s, x) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun x _ => Nat.sub_le x 1)
  have hmul := Nat.mul_le_mul hdiff hbad
  rw [← Finset.prod_sdiff (f := fun x : ℕ => x) hsub,
    ← Finset.prod_sdiff (f := fun x : ℕ => x-1) hsub] at hfull
  nlinarith only [hmul, hfull]

private def smallFermat : Finset ℕ := {5, 17, 257, 65537}

private def listed (m : ℕ) : Prop :=
  m = 1 ∨ m = 5 ∨ m = 85 ∨ m = 21845 ∨ m = 1431655765

private def eligible (m v : ℕ) (s : Finset ℕ) : Prop :=
  3*m < 4*v ∧ ∀ p ∈ s, p*(4*v-3*m) < 4*v

private theorem small_table (s : Finset ℕ) (hs : s ⊆ smallFermat) :
    eligible (∏ x ∈ s, x) (∏ x ∈ s, (x-1)) s ↔ listed (∏ x ∈ s, x) := by
  have table : ∀ t ∈ smallFermat.powerset,
      ((3*(∏ x ∈ t, x) < 4*(∏ x ∈ t, (x-1)) ∧
       ∀ p ∈ t, p*(4*(∏ x ∈ t, (x-1))-3*(∏ x ∈ t, x)) < 4*(∏ x ∈ t, (x-1))) ↔
       ((∏ x ∈ t, x) = 1 ∨ (∏ x ∈ t, x) = 5 ∨ (∏ x ∈ t, x) = 85 ∨
        (∏ x ∈ t, x) = 21845 ∨ (∏ x ∈ t, x) = 1431655765)) := by decide
  exact table s (Finset.mem_powerset.mpr hs)

private theorem small_primes : ∀ p ∈ smallFermat, Nat.Prime p := by
  intro p hp
  simp only [smallFermat, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private theorem totient_product (m : ℕ) (hm : Squarefree m) :
    m.totient = ∏ p ∈ m.primeFactors, (p-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul m, Nat.prod_primeFactors_of_squarefree hm,
    Nat.div_self (Nat.pos_of_ne_zero hm.ne_zero), one_mul]

private theorem small_of_eligible (m : ℕ) (hm : Squarefree m)
    (hpure : ∀ p ∈ m.primeFactors, ∃ j : ℕ, p-1 = 2^j)
    (hel : eligible m m.totient m.primeFactors) : m.primeFactors ⊆ smallFermat := by
  obtain ⟨hpos, hbound⟩ := hel
  have h2 : ¬ 2 ∣ m := by
    rintro ⟨v, rfl⟩
    have ht := Nat.totient_mul (Nat.coprime_of_squarefree_mul hm)
    rw [Nat.totient_prime Nat.prime_two] at ht
    have hv := Nat.totient_le v
    omega
  have h3 : ¬ 3 ∣ m := by
    rintro ⟨v, rfl⟩
    have ht := Nat.totient_mul (Nat.coprime_of_squarefree_mul hm)
    rw [Nat.totient_prime Nat.prime_three] at ht
    have hv := Nat.totient_le v
    omega
  have hform (p : ℕ) (hp : p ∈ m.primeFactors) : ∃ i, p = fermatFactor i := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hp2 := hprime.two_le
    have hgt : 3 < p := by
      by_contra! h
      have hcases : p=2 ∨ p=3 := by omega
      rcases hcases with rfl | rfl
      · exact h2 hdvd
      · exact h3 hdvd
    obtain ⟨j, hj⟩ := hpure p hp
    have he : 2^j + 1 = p := by omega
    have hj0 : j ≠ 0 := by
      rintro rfl
      norm_num at he
      omega
    obtain ⟨i, hi⟩ := Nat.pow_of_pow_add_prime (a:=2) (by decide) hj0 (by rwa [he])
    cases i with
    | zero =>
      norm_num at hi
      subst j
      norm_num at he
      omega
    | succ i =>
      exact ⟨i, by simpa [fermatFactor, Nat.fermatNumber, hi] using he.symm⟩
  have hf : (4294967297 : ℕ) ∉ m.primeFactors := by
    intro hx
    have hd : 641 ∣ (4294967297 : ℕ) := by decide
    have h := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hx)).mp hd
    omega
  have hgap := formal_product_positive (insert 4294967297 m.primeFactors) (by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨4, by decide⟩
    · exact hform p hp)
  rw [Finset.prod_insert hf, Finset.prod_insert hf,
    Nat.prod_primeFactors_of_squarefree hm, ← totient_product m hm] at hgap
  have hsubnum : (4294967297 : ℕ) - 1 = 4294967296 := by decide
  rw [hsubnum] at hgap
  intro p hp
  have hlt : p < 4294967297 := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_right (4*m.totient-3*m) hle
    have hb := hbound p hp
    have hd := Nat.sub_add_cancel (Nat.le_of_lt hpos)
    omega
  obtain ⟨i, hi⟩ := hform p hp
  have hi4 : i < 4 := by
    by_contra! hle
    have hh := Nat.fermatNumber_mono (Nat.succ_le_succ hle)
    change fermatFactor 4 ≤ fermatFactor i at hh
    have he : fermatFactor 4 = 4294967297 := by decide
    omega
  interval_cases i <;> subst p <;> decide

set_option maxRecDepth 10000 in
theorem pure_fermat_eligible_iff (m : ℕ) :
    (Squarefree m ∧ (∀ p ∈ m.primeFactors, ∃ j : ℕ, p - 1 = 2^j) ∧
      3*m < 4*m.totient ∧
      (∀ p ∈ m.primeFactors, p*(4*m.totient-3*m) < 4*m.totient)) ↔
    m = 1 ∨ m = 5 ∨ m = 85 ∨ m = 21845 ∨ m = 1431655765 := by
  change (Squarefree m ∧ _ ∧ eligible m m.totient m.primeFactors) ↔ listed m
  constructor
  · rintro ⟨hm, hpure, hel⟩
    have ht := small_table _ (small_of_eligible m hm hpure hel)
    rw [Nat.prod_primeFactors_of_squarefree hm, ← totient_product m hm] at ht
    exact ht.mp hel
  · intro h
    have hd : m ∣ (5*17*257*65537 : ℕ) := by
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    have htotal : Squarefree (5*17*257*65537 : ℕ) := by
      apply (Nat.squarefree_mul (show (5*17*257 : ℕ).Coprime 65537 by decide)).mpr
      refine ⟨?_, (Nat.squarefree_and_prime_pow_iff_prime.mpr (by norm_num : Nat.Prime 65537)).1⟩
      apply (Nat.squarefree_mul (show (5*17 : ℕ).Coprime 257 by decide)).mpr
      refine ⟨?_, (Nat.squarefree_and_prime_pow_iff_prime.mpr (by norm_num : Nat.Prime 257)).1⟩
      apply (Nat.squarefree_mul (show (5 : ℕ).Coprime 17 by decide)).mpr
      exact ⟨(Nat.squarefree_and_prime_pow_iff_prime.mpr (by norm_num : Nat.Prime 5)).1,
        (Nat.squarefree_and_prime_pow_iff_prime.mpr (by norm_num : Nat.Prime 17)).1⟩
    have hm := htotal.squarefree_of_dvd hd
    have hs := Nat.primeFactors_mono hd (by decide)
    have he : (∏ x ∈ smallFermat, x) = 5*17*257*65537 := by decide
    rw [← he, Nat.primeFactors_prod small_primes] at hs
    have ht := small_table _ hs
    rw [Nat.prod_primeFactors_of_squarefree hm, ← totient_product m hm] at ht
    refine ⟨hm, ?_, ht.mpr h⟩
    intro p hp
    have hh := hs hp
    simp only [smallFermat, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨8, by decide⟩
    · exact ⟨16, by decide⟩

end MathFleet.W28.Erdos50
