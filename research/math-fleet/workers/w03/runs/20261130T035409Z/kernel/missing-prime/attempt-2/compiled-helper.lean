import Mathlib

/-!
The missing-prime combinatorial lemma used in the A086811 integrality proof.
This independent draft is not yet kernel verified or part of a catalog proof.
-/

open scoped BigOperators

namespace A086811Review

def oddPrimesUpTo (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ≠ 2)

theorem sum_odd_primes_gt : ∀ n : ℕ, 5 ≤ n → n < ∑ p ∈ oddPrimesUpTo n, p := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 10
    · interval_cases n <;> decide
    · let m := n / 2
      have hm : 5 ≤ m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hhalf : n ≤ 2 * m + 1 := by dsimp [m]; omega
      have htwice : 2 * m ≤ n := by dsimp [m]; omega
      have hsum := ih m hmn hm
      obtain ⟨p, hp, hmp, hpm⟩ := Nat.bertrand m (by omega)
      have hpn : p ≤ n := hpm.trans htwice
      have hp2 : p ≠ 2 := by omega
      have hpnot : p ∉ oddPrimesUpTo m := by
        intro hmem
        have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        omega
      have hsub : insert p (oddPrimesUpTo m) ⊆ oddPrimesUpTo n := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp2⟩
        · rcases Finset.mem_filter.mp hq with ⟨hqrange, hqprime⟩
          have hqm := Finset.mem_range.mp hqrange
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqprime⟩
      have hle : (∑ q ∈ insert p (oddPrimesUpTo m), q) ≤
          ∑ q ∈ oddPrimesUpTo n, q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
      rw [Finset.sum_insert hpnot] at hle
      omega

private theorem sum_le_prod_of_two_le (S : Finset ℕ) :
    (∀ p ∈ S, 2 ≤ p) → (∑ p ∈ S, p) ≤ ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro h
    have ha2 : 2 ≤ a := h a (Finset.mem_insert_self a S)
    have hS : ∀ p ∈ S, 2 ≤ p := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have hsum := ih hS
    by_cases hempty : S = ∅
    · subst S
      simp
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hb2 := hS b hb
      have hbsum : b ≤ ∑ p ∈ S, p :=
        Finset.single_le_sum (fun p _ => Nat.zero_le p) hb
      have hsum2 : 2 ≤ ∑ p ∈ S, p := le_trans hb2 hbsum
      have ha1 : 1 ≤ a := by omega
      have ha_mul_sum : a ≤ (a - 1) * (∑ p ∈ S, p) := by
        calc
          a ≤ (a - 1) * 2 := by omega
          _ ≤ (a - 1) * (∑ p ∈ S, p) := Nat.mul_le_mul_left (a - 1) hsum2
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      calc
        a + (∑ p ∈ S, p) ≤ (a - 1) * (∑ p ∈ S, p) + (∑ p ∈ S, p) :=
          Nat.add_le_add_right ha_mul_sum _
        _ = ((a - 1) + 1) * (∑ p ∈ S, p) := by ring
        _ = a * (∑ p ∈ S, p) := by rw [Nat.sub_add_cancel ha1]
        _ ≤ a * (∏ p ∈ S, p) := Nat.mul_le_mul_left a hsum

private theorem prod_distinct_primes_dvd (S : Finset ℕ) (a : ℕ) :
    (∀ p ∈ S, p.Prime ∧ p ∣ a) → (∏ p ∈ S, p) ∣ a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    intro h
    have hp := h p (Finset.mem_insert_self p S)
    have hs : ∀ q ∈ S, q.Prime ∧ q ∣ a := fun q hq => h q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply hp.1.coprime_iff_not_dvd.mpr
      intro hpq
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 (hs q hq).1).mp hpq
      exact hpS (heq.symm ▸ hq)
    rw [Finset.prod_insert hpS]
    exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ih hs)

theorem sum_distinct_prime_divisors_le (S : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ a) : (∑ p ∈ S, p) ≤ a := by
  exact (sum_le_prod_of_two_le S (fun p hp => (hS p hp).1.two_le)).trans
    (Nat.le_of_dvd ha (prod_distinct_primes_dvd S a hS))

/-- A positive finite family with total at least five misses an odd prime no
larger than its total. Repeated part values are allowed through distinct indices. -/
theorem exists_odd_prime_not_dvd_parts {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < a i) (hn : 5 ≤ ∑ i ∈ s, a i) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ (∑ i ∈ s, a i) ∧
      ∀ i ∈ s, ¬ p ∣ a i := by
  classical
  let n := ∑ i ∈ s, a i
  let P := oddPrimesUpTo n
  have hgt : n < ∑ p ∈ P, p := sum_odd_primes_gt n hn
  have hmissing : ∃ p ∈ P, ∀ i ∈ s, ¬ p ∣ a i := by
    by_contra hnone
    have hcovered : ∀ p ∈ P, ∃ i ∈ s, p ∣ a i := by
      intro p hp
      by_contra hno
      apply hnone
      refine ⟨p, hp, ?_⟩
      intro i hi hpi
      exact hno ⟨i, hi, hpi⟩
    have hcol : ∀ p ∈ P, p ≤ ∑ i ∈ s, if p ∣ a i then p else 0 := by
      intro p hp
      obtain ⟨i, hi, hpi⟩ := hcovered p hp
      have hle : (if p ∣ a i then p else 0) ≤
          ∑ j ∈ s, if p ∣ a j then p else 0 :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (if p ∣ a j then p else 0)) hi
      simpa [hpi] using hle
    have hrow : ∀ i ∈ s, (∑ p ∈ P, if p ∣ a i then p else 0) ≤ a i := by
      intro i hi
      rw [← Finset.sum_filter]
      apply sum_distinct_prime_divisors_le _ _ (hpos i hi)
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpi⟩
      exact ⟨(Finset.mem_filter.mp hpP).2.1, hpi⟩
    have hbound : (∑ p ∈ P, p) ≤ n := by
      calc
        (∑ p ∈ P, p) ≤ ∑ p ∈ P, ∑ i ∈ s, if p ∣ a i then p else 0 :=
          Finset.sum_le_sum hcol
        _ = ∑ i ∈ s, ∑ p ∈ P, if p ∣ a i then p else 0 := Finset.sum_comm
        _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum hrow
    omega
  obtain ⟨p, hpP, hfree⟩ := hmissing
  rcases Finset.mem_filter.mp hpP with ⟨hprange, hpprime, hp2⟩
  have hpn : p ≤ n := by have := Finset.mem_range.mp hprange; omega
  exact ⟨p, hpprime, hpprime.odd_of_ne_two hp2, hpn, hfree⟩

end A086811Review

example (n : ℕ) (hn : 5 ≤ n) :
    n < ∑ p ∈ (_root_.Finset.range (n + 1)).filter
      (fun p => _root_.Nat.Prime p ∧ p ≠ 2), p :=
  _root_.A086811Review.sum_odd_primes_gt n hn

example (S : _root_.Finset ℕ) (a : ℕ) (ha : 0 < a)
    (hS : ∀ p ∈ S, _root_.Nat.Prime p ∧ p ∣ a) :
    (∑ p ∈ S, p) ≤ a :=
  _root_.A086811Review.sum_distinct_prime_divisors_le S a ha hS

example {ι : Type*} (s : _root_.Finset ι) (a : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < a i) (hn : 5 ≤ ∑ i ∈ s, a i) :
    ∃ p : ℕ, _root_.Nat.Prime p ∧ _root_.Odd p ∧ p ≤ (∑ i ∈ s, a i) ∧
      ∀ i ∈ s, ¬ p ∣ a i :=
  _root_.A086811Review.exists_odd_prime_not_dvd_parts s a hpos hn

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

#print axioms A086811Review.sum_odd_primes_gt
#print axioms A086811Review.sum_distinct_prime_divisors_le
#print axioms A086811Review.exists_odd_prime_not_dvd_parts
#print axioms MathFleetW03Guard.sum_odd_primes_gt
#print axioms MathFleetW03Guard.sum_distinct_prime_divisors_le
#print axioms MathFleetW03Guard.exists_odd_prime_not_dvd_parts
