import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Self-contained combination of the checked bounded-factor and binary-budget lemmas.
Only finiteness for fixed or bounded binary exponent is claimed.
-/

open scoped BigOperators

namespace MathFleet.W36

/-- The elementary product form of the union bound. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf0 : ∀ q ∈ s, 0 ≤ f q) (hf1 : ∀ q ∈ s, f q ≤ 1) :
    1 - ∑ q ∈ s, (1 - f q) ≤ ∏ q ∈ s, f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha0 := hf0 a (Finset.mem_insert_self a s)
      have ha1 := hf1 a (Finset.mem_insert_self a s)
      have h0 : ∀ q ∈ s, 0 ≤ f q := fun q hq => hf0 q (Finset.mem_insert_of_mem hq)
      have h1 : ∀ q ∈ s, f q ≤ 1 := fun q hq => hf1 q (Finset.mem_insert_of_mem hq)
      have hi := ih h0 h1
      have hsum : 0 ≤ ∑ q ∈ s, (1 - f q) :=
        Finset.sum_nonneg fun q hq => sub_nonneg.mpr (h1 q hq)
      have hmul := mul_le_mul_of_nonneg_left hi ha0
      have herr := mul_nonneg (sub_nonneg.mpr ha1) hsum
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      nlinarith

theorem prod_nat_lt_prod_succ {s : Finset ℕ} (hs : s.Nonempty)
    (hpos : ∀ q ∈ s, 0 < q) :
    ∏ q ∈ s, q < ∏ q ∈ s, (q + 1) := by
  exact Finset.prod_lt_prod_of_nonempty hpos (fun q _ => Nat.lt_succ_self q) hs

/-- A rational product with a fixed nontrivial ratio has a small denominator. -/
theorem exists_small_factor {A B k : ℕ} {s : Finset ℕ}
    (hAB : A < B) (hcard : s.card ≤ k)
    (heq : A * (∏ q ∈ s, (q + 1)) = B * (∏ q ∈ s, q)) :
    ∃ q ∈ s, q < B * k := by
  have hB : (0 : ℚ) < B := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le A) hAB)
  have hD : (0 : ℚ) < (B : ℚ) * k + 1 := by positivity
  have heqQ : (A : ℚ) * (∏ q ∈ s, ((q : ℚ) + 1)) =
      B * (∏ q ∈ s, (q : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ℚ)) heq
  have hprod : (∏ q ∈ s, (q : ℚ) / (q + 1)) = (A : ℚ) / B := by
    rw [Finset.prod_div_distrib]
    apply (div_eq_div_iff (ne_of_gt (Finset.prod_pos (fun q _ => by positivity)))
      (ne_of_gt hB)).2
    nlinarith [heqQ]
  have hunion := one_sub_sum_le_prod s (fun q : ℕ => (q : ℚ) / (q + 1))
    (fun q _ => by positivity)
    (fun q _ => (div_le_one (by positivity)).2 (by linarith))
  rw [hprod] at hunion
  by_contra hnone
  push Not at hnone
  have hterm (q : ℕ) (hq : q ∈ s) :
      (1 : ℚ) - q / (q + 1) ≤ 1 / ((B : ℚ) * k + 1) := by
    have hq : (B : ℚ) * k ≤ q := by exact_mod_cast hnone q hq
    have hidentity : (1 : ℚ) - q / (q + 1) = 1 / (q + 1) := by
      field_simp; ring
    rw [hidentity]
    exact one_div_le_one_div_of_le hD (by linarith)
  have hsum : (∑ q ∈ s, ((1 : ℚ) - q / (q + 1))) ≤
      (k : ℚ) / ((B : ℚ) * k + 1) := by
    calc
      _ ≤ ∑ _q ∈ s, (1 : ℚ) / ((B : ℚ) * k + 1) := Finset.sum_le_sum hterm
      _ = (s.card : ℚ) * (1 / ((B : ℚ) * k + 1)) := by simp
      _ ≤ (k : ℚ) / ((B : ℚ) * k + 1) := by
        have hc : (s.card : ℚ) ≤ k := by exact_mod_cast hcard
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1 : ℚ) / ((B : ℚ) * k + 1))
  have hstrict : (k : ℚ) / ((B : ℚ) * k + 1) < 1 / B := by
    apply (div_lt_div_iff₀ hD hB).2
    nlinarith
  have hgap : (A : ℚ) / B ≤ 1 - 1 / B := by
    apply (div_le_iff₀ hB).2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hB)]
    have hab1 : A + 1 ≤ B := hAB
    have habQ : (A : ℚ) + 1 ≤ B := by exact_mod_cast hab1
    linarith
  linarith


/-- If the numerator is at least the denominator, every positive-factor solution is empty. -/
theorem eq_empty_of_product_eq_of_le {A B : ℕ} {s : Finset ℕ}
    (hA : 0 < A) (hBA : B ≤ A) (hpos : ∀ q ∈ s, 0 < q)
    (heq : A * (∏ q ∈ s, (q + 1)) = B * (∏ q ∈ s, q)) : s = ∅ := by
  by_contra hs
  have hp := prod_nat_lt_prod_succ (Finset.nonempty_iff_ne_empty.mpr hs) hpos
  have hlt := Nat.mul_lt_mul_of_pos_left hp hA
  have hle := Nat.mul_le_mul_right (∏ q ∈ s, q) hBA
  nlinarith

/-- Finite sets of positive factors representing a fixed rational product, with a size bound. -/
def ProductSolutions (A B k : ℕ) : Set (Finset ℕ) :=
  {s | s.card ≤ k ∧ (∀ q ∈ s, 0 < q) ∧
    A * (∏ q ∈ s, (q + 1)) = B * (∏ q ∈ s, q)}

/-- A fixed rational product admits only finitely many positive-factor sets of bounded size. -/
theorem finite_product_solutions : ∀ k A B : ℕ, 0 < A → (ProductSolutions A B k).Finite := by
  classical
  intro k
  induction k with
  | zero =>
      intro A B hA
      refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
      intro s hs
      have hc : s.card = 0 := Nat.eq_zero_of_le_zero hs.1
      simpa only [Set.mem_singleton_iff] using Finset.card_eq_zero.mp hc
  | succ k ih =>
      intro A B hA
      by_cases hAB : A < B
      · have hfinite :
            (⋃ q ∈ Set.Iio (B * (k + 1)),
              (fun t : Finset ℕ => insert q t) ''
                ProductSolutions (A * (q + 1)) (B * q) k).Finite := by
          apply (Set.finite_Iio (B * (k + 1))).biUnion
          intro q hq
          exact (ih (A * (q + 1)) (B * q) (by positivity)).image _
        refine hfinite.subset ?_
        intro s hs
        obtain ⟨q, hq, hsmall⟩ := exists_small_factor hAB hs.1 hs.2.2
        apply Set.mem_iUnion_of_mem q
        apply Set.mem_iUnion_of_mem hsmall
        refine ⟨s.erase q, ?_, Finset.insert_erase hq⟩
        refine ⟨?_, ?_, ?_⟩
        · exact Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hq).trans_le hs.1)
        · exact fun r hr => hs.2.1 r (Finset.mem_of_mem_erase hr)
        · have heq := hs.2.2
          rw [← Finset.insert_erase hq] at heq
          simp only [Finset.prod_insert (Finset.notMem_erase q s)] at heq
          simpa only [Nat.mul_assoc] using heq
      · refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
        intro s hs
        exact eq_empty_of_product_eq_of_le hA (Nat.le_of_not_gt hAB) hs.2.1 hs.2.2


/-- The products themselves form a finite set under the same cardinality restriction. -/
theorem finite_solution_products (k A B : ℕ) (hA : 0 < A) :
    ((fun s : Finset ℕ => ∏ q ∈ s, q) '' ProductSolutions A B k).Finite :=
  (finite_product_solutions k A B hA).image _


end MathFleet.W36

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

namespace UnitaryPerfectResearch

/-- Odd factor sets satisfying the complete balance equation at a fixed binary exponent. -/
def OddFactorSolutions (a : ℕ) : Set (Finset ℕ) :=
  {s | (∀ q ∈ s, Odd q) ∧
    (2 ^ a + 1) * (∏ q ∈ s, (q + 1)) =
      2 ^ (a + 1) * (∏ q ∈ s, q)}

/-- For each fixed binary exponent, only finitely many odd factor sets balance. -/
theorem finite_odd_factor_solutions (a : ℕ) : (OddFactorSolutions a).Finite := by
  refine (MathFleet.W36.finite_product_solutions (a + 1)
    (2 ^ a + 1) (2 ^ (a + 1)) (by positivity)).subset ?_
  intro s hs
  exact ⟨component_count_le_binary_budget s a hs.1 hs.2,
    fun q hq => (hs.1 q hq).pos, hs.2⟩

/-- The natural numbers represented by balanced odd factors at one fixed binary exponent. -/
def BinaryBalanceNumbers (a : ℕ) : Set ℕ :=
  (fun s : Finset ℕ => 2 ^ a * (∏ q ∈ s, q)) '' OddFactorSolutions a

theorem finite_binary_balance_numbers (a : ℕ) : (BinaryBalanceNumbers a).Finite :=
  (finite_odd_factor_solutions a).image _

/-- Explicit existential form of finiteness at one fixed binary exponent. -/
theorem finite_fixed_binary_exponent (a : ℕ) :
    {n : ℕ | ∃ s : Finset ℕ,
      (∀ q ∈ s, Odd q) ∧
      (2 ^ a + 1) * (∏ q ∈ s, (q + 1)) =
        2 ^ (a + 1) * (∏ q ∈ s, q) ∧
      n = 2 ^ a * (∏ q ∈ s, q)}.Finite := by
  refine (finite_binary_balance_numbers a).subset ?_
  rintro n ⟨s, hodd, hbalance, rfl⟩
  exact ⟨s, ⟨hodd, hbalance⟩, rfl⟩

/-- Uniform finiteness when the binary exponent ranges over a fixed bounded interval. -/
theorem finite_bounded_binary_exponent (A : ℕ) :
    {n : ℕ | ∃ a ≤ A, ∃ s : Finset ℕ,
      (∀ q ∈ s, Odd q) ∧
      (2 ^ a + 1) * (∏ q ∈ s, (q + 1)) =
        2 ^ (a + 1) * (∏ q ∈ s, q) ∧
      n = 2 ^ a * (∏ q ∈ s, q)}.Finite := by
  have hf : (⋃ a ∈ Set.Iic A, BinaryBalanceNumbers a).Finite :=
    (Set.finite_Iic A).biUnion fun a _ => finite_binary_balance_numbers a
  refine hf.subset ?_
  rintro n ⟨a, ha, s, hodd, hbalance, rfl⟩
  apply Set.mem_iUnion_of_mem a
  apply Set.mem_iUnion_of_mem ha
  exact ⟨s, ⟨hodd, hbalance⟩, rfl⟩

end UnitaryPerfectResearch

#print axioms UnitaryPerfectResearch.finite_odd_factor_solutions
#print axioms UnitaryPerfectResearch.finite_binary_balance_numbers
#print axioms UnitaryPerfectResearch.finite_fixed_binary_exponent
#print axioms UnitaryPerfectResearch.finite_bounded_binary_exponent
