import Mathlib

/-!
# Exact counting of eligible uniform supports

For a finite family of `r`-element supports inside `I`, count the eligible
members over all `t`-element subsets of `I`. Each support occurs in exactly
`choose (I.card - r) (t - r)` such subsets. The hypothesis `r ≤ t` is retained
explicitly because subtraction in the displayed natural-number formula is
truncated. No graph, independence, or C4-freeness hypothesis is needed.
-/

namespace Erdos159Research

open Finset
open scoped BigOperators

universe u v
variable {α : Type u} {β : Type v} [DecidableEq α]

/-- Sum the eligible cardinalities by first counting each uniform support. -/
theorem sum_uniform_supported_card
    (I : Finset α) (B : Finset β) (S : β → Finset α) (r t : ℕ)
    (hsub : ∀ b ∈ B, S b ⊆ I)
    (hsize : ∀ b ∈ B, (S b).card = r)
    (hrt : r ≤ t) :
    (∑ T ∈ I.powersetCard t, (B.filter (fun b => S b ⊆ T)).card) =
      B.card * Nat.choose (I.card - r) (t - r) := by
  classical
  calc
    (∑ T ∈ I.powersetCard t, (B.filter (fun b => S b ⊆ T)).card) =
        ∑ T ∈ I.powersetCard t, ∑ b ∈ B, if S b ⊆ T then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro T _hT
      exact Finset.card_filter (fun b => S b ⊆ T) B
    _ = ∑ b ∈ B, ∑ T ∈ I.powersetCard t, if S b ⊆ T then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ _b ∈ B, Nat.choose (I.card - r) (t - r) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [← Finset.card_filter (fun T => S b ⊆ T) (I.powersetCard t)]
      have hbt : (S b).card ≤ t := by
        rw [hsize b hb]
        exact hrt
      simpa only [hsize b hb] using
        Finset.card_filter_powersetCard_subset (S b) I t (hsub b hb) hbt
    _ = B.card * Nat.choose (I.card - r) (t - r) := by simp

end Erdos159Research
