import Mathlib

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

noncomputable def originalDictionaryPairs {X Y : Type*} [Fintype Y] (B : Finset X) (Λ : X → Finset Y) :
    Finset (X × Y) := (B ×ˢ univ).filter fun z => z.2 ∈ Λ z.1

theorem mem_original_dictionary_pairs {X Y : Type*} [Fintype Y] (B : Finset X) (Λ : X → Finset Y)
    (x : X) (y : Y) : (x,y) ∈ originalDictionaryPairs B Λ ↔ x ∈ B ∧ y ∈ Λ x := by
  classical
  simp [originalDictionaryPairs]

theorem card_original_dictionary_pairs {X Y : Type*} [Fintype Y] (B : Finset X) (Λ : X → Finset Y) :
    (originalDictionaryPairs B Λ).card=∑ x ∈ B, (Λ x).card := by
  classical
  calc
    _ = ∑ z ∈ B ×ˢ (univ : Finset Y), if z.2 ∈ Λ z.1 then (1:ℕ) else 0 := by
      simp only [originalDictionaryPairs,sum_boole]
    _ = _ := by rw [sum_product]; simp

/-- Every real finite model list extracted from the entire original dictionary
has a bound independent of the ambient field size after normalizing by the
number of sites retained per model. -/
theorem original_dictionary_model_budget {X Y : Type*} [Fintype Y] (B : Finset X) (Λ : X → Finset Y)
    (M u : ℕ) (r R : ℝ) (rank : ∀ x ∈ B, ((Λ x).card:ℝ)*r^2 ≤ R)
    (cost : M*u ≤ (originalDictionaryPairs B Λ).card) :
    (M:ℝ)*u*r^2 ≤ R*B.card := by
  classical
  have raw : (M:ℝ)*u ≤ ((originalDictionaryPairs B Λ).card:ℝ) := by exact_mod_cast cost
  apply (mul_le_mul_of_nonneg_right raw (sq_nonneg _)).trans
  rw [card_original_dictionary_pairs,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ _x ∈ B, R := sum_le_sum rank
    _ = _ := by simp [mul_comm]

end E138Regularity.PhysicalProbeSampling
