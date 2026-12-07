import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Finset.Prod

namespace Erdos66.PairCount

open Finset
open scoped Classical

noncomputable def initial (A : Set ℕ) (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter (· ∈ A)

noncomputable def box (A : Set ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (initial A N).product (initial A N)

theorem mem_box {A : Set ℕ} {N : ℕ} (p : ℕ × ℕ) :
    p ∈ box A N ↔ (p.1 < N + 1 ∧ p.1 ∈ A) ∧ (p.2 < N + 1 ∧ p.2 ∈ A) := by
  change p ∈ (initial A N) ×ˢ (initial A N) ↔ _
  simp only [mem_product, initial, mem_filter, mem_range]

noncomputable def pairs (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)

theorem cumulative_eq (A : Set ℕ) (N : ℕ) :
    (∑ n ∈ range (N + 1), (pairs A n).card) =
      ((box A N).filter (fun p ↦ p.1 + p.2 ∈ range (N + 1))).card := by
  rw [← sum_card_fiberwise_eq_card_filter (box A N) (range (N + 1)) (fun p ↦ p.1 + p.2)]
  apply sum_congr rfl
  intro n hn
  have hn' := mem_range.mp hn
  apply congrArg Finset.card
  ext ⟨x, y⟩
  simp only [pairs, mem_filter, mem_box, mem_antidiagonal]
  constructor
  · rintro ⟨he, ha, hb⟩
    exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, he⟩
  · rintro ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, he⟩
    exact ⟨he, ha, hb⟩

theorem count_sandwich (A : Set ℕ) (N : ℕ) :
    (∑ n ∈ range (N + 1), (pairs A n).card) ≤ (initial A N).card ^ 2 ∧
    (initial A N).card ^ 2 ≤ ∑ n ∈ range (2 * N + 1), (pairs A n).card := by
  rw [cumulative_eq, cumulative_eq, pow_two, ← card_product]
  constructor
  · exact card_le_card (filter_subset ..)
  · apply card_le_card
    rintro ⟨x, y⟩ hp
    rcases mem_product.mp hp with ⟨h₁, h₂⟩
    rcases mem_filter.mp h₁ with ⟨hx, ha⟩
    rcases mem_filter.mp h₂ with ⟨hy, hb⟩
    have hx' := mem_range.mp hx
    have hy' := mem_range.mp hy
    simp only [mem_filter, mem_box, mem_range]
    exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, by omega⟩

end Erdos66.PairCount

#print axioms Erdos66.PairCount.count_sandwich
