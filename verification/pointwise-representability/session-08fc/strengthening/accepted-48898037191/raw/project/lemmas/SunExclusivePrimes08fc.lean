import lemmas.SunProductNormA62e
import lemmas.SunSpacedProduct08fc
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Exclusive inert prime factors charged to a correcting multiplier

Session sess-20261211-2258-08fc. The local obstruction pair is the
91c7b2/062e argument formalized by a639; its charge to the correcting
multiplier is a62e's `charge_prime`. The exclusive-prime counting argument
was described in a62e's product-norm notes. This file formalizes the
selection, disjointness and finite count without constructing a multiplier.
-/

namespace SunExclusivePrimes08fc

open SunPrimitiveObstructions (Norm Obstructs)
open SunSharpResidualA639 (Screened)

/-- Retain from the two obstruction primes exactly those absent from T.
Every retained prime divides the multiplier and is exclusive to this row. -/
theorem exclusive_primes {h r T : ℕ} (hh : 0 < h) (ht : 0 < T)
    (screen : Screened r) (bad : ¬ Norm r) (total : Norm (h * (r * T))) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧
      (∀ p ∈ E, p ∈ h.primeFactors ∧ 9283 ≤ p ∧ p % 4 = 3 ∧ p ∣ r ∧ ¬ p ∣ T) ∧
      (Nat.gcd r T < 9283 → 2 ≤ E.card) ∧
      (Nat.gcd r T < 86434013 → 1 ≤ E.card) := by
  obtain ⟨p, q, hp, hpq, hq, op, oq, _⟩ := SunSharpResidualA639.large_pair screen bad
  have ne : p ≠ q := ne_of_lt hpq
  have gp : 0 < Nat.gcd r T := Nat.gcd_pos_of_pos_left T screen.1
  have cop : Nat.Coprime p q :=
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors op.1)
      (Nat.prime_of_mem_primeFactors oq.1)).mpr ne
  have lower : 86434013 ≤ p * q := by
    calc
      86434013 = 9283 * 9311 := by decide
      _ ≤ p * q := Nat.mul_le_mul hp hq
  have exclusive {l : ℕ} (ob : Obstructs l r) (absent : ¬ l ∣ T) :
      l ∈ h.primeFactors := by
    rcases SunProductNormA62e.charge_prime hh screen.1 ht ob total with shared | charged
    · exact False.elim (absent (dvd_trans shared (Nat.gcd_dvd_right r T)))
    · exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors ob.1, charged.1, hh.ne'⟩
  let E : Finset ℕ := ({p, q} : Finset ℕ).filter (fun l => ¬ l ∣ T)
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · calc
      E.card ≤ ({p, q} : Finset ℕ).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 2 := by simp [ne]
  · intro l hl
    obtain ⟨pair, absent⟩ := Finset.mem_filter.mp hl
    rcases Finset.mem_insert.mp pair with rfl | singleton
    · exact ⟨exclusive op absent, hp, op.2.1, Nat.dvd_of_mem_primeFactors op.1, absent⟩
    · have eq : l = q := Finset.mem_singleton.mp singleton
      subst l
      exact ⟨exclusive oq absent, by omega, oq.2.1,
        Nat.dvd_of_mem_primeFactors oq.1, absent⟩
  · intro small
    have absentp : ¬ p ∣ T := by
      intro shared
      have bound := Nat.le_of_dvd gp (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors op.1) shared)
      omega
    have absentq : ¬ q ∣ T := by
      intro shared
      have bound := Nat.le_of_dvd gp (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors oq.1) shared)
      omega
    have kept : E = ({p, q} : Finset ℕ) := by
      apply Finset.ext
      intro l
      constructor
      · intro hl
        exact (Finset.mem_filter.mp hl).1
      · intro hl
        apply Finset.mem_filter.mpr
        refine ⟨hl, ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | singleton
        · exact absentp
        · have eq : l = q := Finset.mem_singleton.mp singleton
          subst l
          exact absentq
    rw [kept]
    simp [ne]
  · intro small
    have someAbsent : ¬ p ∣ T ∨ ¬ q ∣ T := by
      by_cases sharedp : p ∣ T
      · right
        intro sharedq
        have pg := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors op.1) sharedp
        have qg := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors oq.1) sharedq
        exact (Nat.not_le_of_gt small)
          (lower.trans (Nat.le_of_dvd gp (cop.mul_dvd_of_dvd_of_dvd pg qg)))
      · exact Or.inl sharedp
    have nonempty : E.Nonempty := by
      rcases someAbsent with absentp | absentq
      · exact ⟨p, by simp [E, absentp]⟩
      · exact ⟨q, by simp [E, absentq]⟩
    exact Finset.card_pos.mpr nonempty

private theorem positive_product (S : Finset ℕ) :
    (∀ s ∈ S, 0 < s) → 0 < ∏ s ∈ S, s := by
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp
  · intro r A fresh ih positive
    rw [Finset.prod_insert fresh]
    exact Nat.mul_pos (positive r (Finset.mem_insert_self r A))
      (ih (fun s hs => positive s (Finset.mem_insert_of_mem hs)))

/-- Failed screened rows supply disjoint exclusive inert primes. Rows with
shared factor below 9283 pay two primes; the other rows below 86434013 pay
at least one. The conclusion supplies an actual set of multiplier primes. -/
theorem exclusive_obstruction_set (S : Finset ℕ) {h : ℕ} (hh : 0 < h)
    (screens : ∀ r ∈ S, Screened r) (bad : ∀ r ∈ S, ¬ Norm r)
    (total : Norm (h * ∏ r ∈ S, r)) :
    ∃ P : Finset ℕ, P ⊆ h.primeFactors ∧
      (∀ p ∈ P, 9283 ≤ p ∧ p % 4 = 3) ∧
      2 * (S.filter (fun r => Nat.gcd r (∏ s ∈ S.erase r, s) < 9283)).card +
        (S.filter (fun r => 9283 ≤ Nat.gcd r (∏ s ∈ S.erase r, s) ∧
          Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013)).card ≤ P.card := by
  classical
  let g (r : ℕ) := Nat.gcd r (∏ s ∈ S.erase r, s)
  have select (r : ℕ) : ∃ E : Finset ℕ, r ∈ S →
      E.card ≤ 2 ∧
      (∀ p ∈ E, p ∈ h.primeFactors ∧ 9283 ≤ p ∧ p % 4 = 3 ∧ p ∣ r ∧
        ¬ p ∣ (∏ s ∈ S.erase r, s)) ∧
      (g r < 9283 → 2 ≤ E.card) ∧ (g r < 86434013 → 1 ≤ E.card) := by
    by_cases hr : r ∈ S
    · have rest : 0 < ∏ s ∈ S.erase r, s := positive_product _
        (fun s hs => (screens s (Finset.mem_of_mem_erase hs)).1)
      have factored : Norm (h * (r * ∏ s ∈ S.erase r, s)) := by
        rw [Finset.mul_prod_erase S (fun s => s) hr]
        exact total
      obtain ⟨E, good⟩ := exclusive_primes hh rest (screens r hr) (bad r hr) factored
      exact ⟨E, fun _ => good⟩
    · exact ⟨∅, fun hr' => False.elim (hr hr')⟩
  let E (r : ℕ) : Finset ℕ := Classical.choose (select r)
  have good (r : ℕ) (hr : r ∈ S) := (Classical.choose_spec (select r)) hr
  have separate : (S : Set ℕ).PairwiseDisjoint E := by
    intro r hr s hs ne
    apply Finset.disjoint_left.mpr
    intro p pr ps
    have rp := (good r hr).2.1 p pr
    have sp := (good s hs).2.1 p ps
    have member : r ∈ S.erase s := Finset.mem_erase.mpr ⟨ne, hr⟩
    have divides : r ∣ ∏ u ∈ S.erase s, u :=
      ⟨∏ u ∈ (S.erase s).erase r, u,
        (Finset.mul_prod_erase (S.erase s) (fun u => u) member).symm⟩
    exact sp.2.2.2.2 (dvd_trans rp.2.2.2.1 divides)
  refine ⟨S.biUnion E, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp
    exact ((good r hr).2.1 p hpr).1
  · intro p hp
    obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp
    have bounds := (good r hr).2.1 p hpr
    exact ⟨bounds.2.1, bounds.2.2.1⟩
  · have weighted :
        (∑ r ∈ S, ((if g r < 9283 then 2 else 0) +
          (if 9283 ≤ g r ∧ g r < 86434013 then 1 else 0))) ≤
        ∑ r ∈ S, (E r).card := by
      apply Finset.sum_le_sum
      intro r hr
      by_cases low : g r < 9283
      · have notMid : ¬ (9283 ≤ g r ∧ g r < 86434013) := by omega
        simpa only [if_pos low, if_neg notMid, add_zero] using (good r hr).2.2.1 low
      · by_cases mid : 9283 ≤ g r ∧ g r < 86434013
        · simpa only [if_neg low, if_pos mid, zero_add] using (good r hr).2.2.2 mid.2
        · simp only [if_neg low, if_neg mid, zero_add]
          exact Nat.zero_le _
    have count :
        (∑ r ∈ S, ((if g r < 9283 then 2 else 0) +
          (if 9283 ≤ g r ∧ g r < 86434013 then 1 else 0))) =
        2 * (S.filter (fun r => g r < 9283)).card +
          (S.filter (fun r => 9283 ≤ g r ∧ g r < 86434013)).card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [Nat.mul_comm]
    calc
      2 * (S.filter (fun r => g r < 9283)).card +
          (S.filter (fun r => 9283 ≤ g r ∧ g r < 86434013)).card =
          (∑ r ∈ S, ((if g r < 9283 then 2 else 0) +
            (if 9283 ≤ g r ∧ g r < 86434013 then 1 else 0))) := count.symm
      _ ≤ ∑ r ∈ S, (E r).card := weighted
      _ = (S.biUnion E).card := (Finset.card_biUnion separate).symm

/-- The distinct prime factor count of the multiplier is at least 2U+V. -/
theorem prime_factor_count (S : Finset ℕ) {h : ℕ} (hh : 0 < h)
    (screens : ∀ r ∈ S, Screened r) (bad : ∀ r ∈ S, ¬ Norm r)
    (total : Norm (h * ∏ r ∈ S, r)) :
    2 * (S.filter (fun r => Nat.gcd r (∏ s ∈ S.erase r, s) < 9283)).card +
      (S.filter (fun r => 9283 ≤ Nat.gcd r (∏ s ∈ S.erase r, s) ∧
        Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013)).card ≤ h.primeFactors.card := by
  obtain ⟨P, subset, _, count⟩ := exclusive_obstruction_set S hh screens bad total
  exact count.trans (Finset.card_le_card subset)

/-- The multiplier is at least the product of 2U+V consecutive numbers
9283, 9287, 9291, ... . Distinct selected primes give the spacing, and
their squarefree product divides the actual correcting multiplier. -/
theorem multiplier_progression_bound (S : Finset ℕ) {h : ℕ} (hh : 0 < h)
    (screens : ∀ r ∈ S, Screened r) (bad : ∀ r ∈ S, ¬ Norm r)
    (total : Norm (h * ∏ r ∈ S, r)) :
    SunSpacedProduct08fc.progressionProduct 9283 4
      (2 * (S.filter (fun r => Nat.gcd r (∏ s ∈ S.erase r, s) < 9283)).card +
        (S.filter (fun r => 9283 ≤ Nat.gcd r (∏ s ∈ S.erase r, s) ∧
          Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013)).card) ≤ h := by
  obtain ⟨P, subset, bounds, count⟩ := exclusive_obstruction_set S hh screens bad total
  have product_eq : (P.sort (· ≤ ·)).prod = ∏ p ∈ P, p :=
    (P.sort_perm_toList (· ≤ ·)).prod_eq.trans (Finset.prod_toList P)
  apply SunSpacedProduct08fc.multiplier_lower_bound (P.sort (· ≤ ·)) hh
  · simpa only [Finset.length_sort] using count
  · intro p hp
    exact (bounds p ((Finset.mem_sort (· ≤ ·)).mp hp)).1
  · intro p hp
    exact (bounds p ((Finset.mem_sort (· ≤ ·)).mp hp)).2
  · exact P.sortedLT_sort.pairwise
  · rw [product_eq]
    exact dvd_trans
      (Finset.prod_dvd_prod_of_subset P h.primeFactors (fun p => p) subset)
      (Nat.prod_primeFactors_dvd h)

end SunExclusivePrimes08fc
