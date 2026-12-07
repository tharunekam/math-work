import RamseyPaleyAlteration
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos77ProductAlteration

open Finset

/-- Every h-sample contains on average at most the stated number of
(s+1)-subsets lying in one block. Distinct blocks may overlap arbitrarily. -/
theorem exists_block_packing_of_sample {α : Type*} [DecidableEq α]
    (V : Finset α) (blocks : Finset (Finset α)) {b s h m : ℕ}
    (inside : ∀ B ∈ blocks, B ⊆ V ∧ B.card ≤ b) (sh : s+1 ≤ h) (mh : m ≤ h)
    (certificate : blocks.card * b.choose (s+1) * (V.card-(s+1)).choose (h-(s+1)) <
      V.card.choose h * (h-m+1)) :
    ∃ S ⊆ V, m ≤ S.card ∧ ∀ B ∈ blocks, (S ∩ B).card ≤ s := by
  classical
  let F := blocks.biUnion (fun B => B.powersetCard (s+1))
  have uniform : ∀ e ∈ F, e ⊆ V ∧ e.card = s+1 := by
    intro e he
    obtain ⟨B, hB, heB⟩ := mem_biUnion.mp he
    obtain ⟨eB, ce⟩ := mem_powersetCard.mp heB
    exact ⟨eB.trans (inside B hB).1, ce⟩
  have cardF : F.card ≤ blocks.card * b.choose (s+1) := by
    calc
      _ ≤ ∑ B ∈ blocks, (B.powersetCard (s+1)).card := card_biUnion_le
      _ ≤ ∑ _B ∈ blocks, b.choose (s+1) := by
        apply sum_le_sum
        intro B hB
        rw [card_powersetCard]
        exact Nat.choose_le_choose _ (inside B hB).2
      _ = _ := by simp
  obtain ⟨S, sV, sm, avoid⟩ := exists_avoiding_of_sample V F (Nat.succ_pos s)
    sh mh uniform ((Nat.mul_le_mul_right _ cardF).trans_lt certificate)
  refine ⟨S, sV, sm, ?_⟩
  intro B hB
  by_contra! large
  obtain ⟨e, esub, ecard⟩ := exists_subset_card_eq (s := S ∩ B) large
  apply avoid e (mem_biUnion.mpr ⟨B, hB, mem_powersetCard.mpr ⟨esub.trans inter_subset_right, ecard⟩⟩)
  exact esub.trans inter_subset_left

end Erdos77ProductAlteration

#print axioms Erdos77ProductAlteration.exists_block_packing_of_sample
