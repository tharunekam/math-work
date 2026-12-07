import Mathlib
import ThirdGradeMass

namespace Erdos132.ThirdGradeMass

open Finset
open scoped BigOperators

variable {ι : Type*}

/-- The sum on the left groups physical pairs by their length; the one on the
right groups the same pairs by their subparent. Every occupied length is abundant. -/
theorem surplus {k n : ℕ} (positive : 0 < k) (S : Finset ι) (block : ι → Block)
    (count : Fin k → ℕ) (abundant : ∀ j, n < count j)
    (population : ∑ i ∈ S, size (block i) = n)
    (exact_bank : ∑ j, count j = ∑ i ∈ S, cross (block i)) :
    ∃ i ∈ S, k * size (block i) < cross (block i) := by
  classical
  have lower : (∑ _j : Fin k, n+1) ≤ ∑ j, count j :=
    sum_le_sum (fun j _ => abundant j)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at lower
  by_contra! no
  have upper : (∑ i ∈ S, cross (block i)) ≤ ∑ i ∈ S, k * size (block i) :=
    sum_le_sum no
  rw [← Finset.mul_sum, population] at upper
  rw [exact_bank, Nat.mul_add, Nat.mul_one] at lower
  omega

theorem palette_le_three {k n : ℕ} (S : Finset ι) (block : ι → Block)
    (count : Fin k → ℕ) (abundant : ∀ j, n < count j)
    (population : ∑ i ∈ S, size (block i) = n)
    (exact_bank : ∑ j, count j = ∑ i ∈ S, cross (block i)) : k ≤ 3 := by
  classical
  by_contra! h
  obtain ⟨i, _, rich⟩ := surplus (by omega : 0 < k) S block count abundant population exact_bank
  have u := cross_cap (block i)
  have w := Nat.mul_le_mul_right (size (block i)) (by omega : 4 ≤ k)
  omega

theorem two_witness {n : ℕ} (S : Finset ι) (block : ι → Block)
    (count : Fin 2 → ℕ) (abundant : ∀ j, n < count j)
    (population : ∑ i ∈ S, size (block i) = n)
    (exact_bank : ∑ j, count j = ∑ i ∈ S, cross (block i))
    (cap : ∀ i ∈ S, diamondCap (block i)) :
    ∃ i ∈ S, 7 ≤ size (block i) ∧ hasChildAndOthers (block i) 3 4 := by
  obtain ⟨i, hi, h⟩ := surplus (by decide : 0 < 2) S block count abundant population exact_bank
  exact ⟨i, hi, two_shape _ h (cap i hi)⟩

theorem three_witness {n : ℕ} (S : Finset ι) (block : ι → Block)
    (count : Fin 3 → ℕ) (abundant : ∀ j, n < count j)
    (population : ∑ i ∈ S, size (block i) = n)
    (exact_bank : ∑ j, count j = ∑ i ∈ S, cross (block i)) :
    ∃ i ∈ S, 10 ≤ size (block i) ∧ hasChildAndOthers (block i) 4 6 := by
  obtain ⟨i, hi, h⟩ := surplus (by decide : 0 < 3) S block count abundant population exact_bank
  exact ⟨i, hi, three_shape _ h⟩

/-- All short and cross pairs belong to their subparent. -/
theorem one_impossible {n : ℕ} (S : Finset ι) (block : ι → Block)
    (short : ι → ℕ) (short_abundant : n < ∑ i ∈ S, short i)
    (cross_abundant : n < ∑ i ∈ S, cross (block i))
    (population : ∑ i ∈ S, size (block i) = n)
    (pair_cap : ∀ i ∈ S, short i + cross (block i) ≤ pairs (size (block i)))
    (circles : ∀ i ∈ S, oneColor (block i)) : False := by
  classical
  have total : (∑ i ∈ S, (short i + cross (block i))) ≤ ∑ i ∈ S, 2 * size (block i) :=
    sum_le_sum (fun i hi => (pair_cap i hi).trans (one_small _ (circles i hi)).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, population] at total
  omega

theorem not_abundant {n : ℕ} (S : Finset ι) (block : ι → Block) (colour : ι → ℕ)
    (population : ∑ i ∈ S, size (block i) = n) (local_cap : ∀ i ∈ S, colour i ≤ size (block i)) :
    ¬ n < ∑ i ∈ S, colour i := by
  have h := Finset.sum_le_sum local_cap
  rw [population] at h
  exact Nat.not_lt_of_ge h

#print axioms surplus
#print axioms palette_le_three
#print axioms two_witness
#print axioms three_witness
#print axioms one_impossible
#print axioms not_abundant

end Erdos132.ThirdGradeMass
