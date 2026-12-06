import Mathlib

/-! Generic soundness facts for the closed-neighborhood branching census.
The concrete enumeration is external, not a kernel proof. -/
namespace MO364725.Resume.CubicSeventeenFinal

theorem forced_choice_unique {α : Type*} [DecidableEq α]
    (N S T : Finset α) (h : (N ∩ S).card = 3)
    (ht : T.card = 3) (hn : T ⊆ N) (hs : T ⊆ S) :
    T = N ∩ S := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact Finset.mem_inter.mpr ⟨hn hx, hs hx⟩
  · rw [h, ht]

theorem compatible_choice {α : Type*} [DecidableEq α]
    (N S I O : Finset α) (hi : I ⊆ S) (ho : Disjoint O S)
    (h : (N ∩ S).card = 3) :
    ∃ T : Finset α, T ⊆ N ∧ T.card = 3 ∧ T ⊆ S ∧
      Disjoint T O ∧ N ∩ I ⊆ T ∧ Disjoint (N \ T) S := by
  refine ⟨N ∩ S, Finset.inter_subset_left, h, Finset.inter_subset_right, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.disjoint_left.mp ho) hb (Finset.mem_inter.mp ha).2
  · intro a ha
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1, hi (Finset.mem_inter.mp ha).2⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hb⟩)

theorem branch_union_cap {α : Type*} [DecidableEq α]
    (I T S : Finset α) (hi : I ⊆ S) (ht : T ⊆ S) (hc : S.card = 17) :
    (I ∪ T).card ≤ 17 := by
  rw [← hc]
  apply Finset.card_le_card
  intro a ha
  rcases Finset.mem_union.mp ha with h | h
  · exact hi h
  · exact ht h

theorem saturated_selected {α : Type*} [DecidableEq α]
    (I S : Finset α) (hi : I ⊆ S) (hI : I.card = 17) (hS : S.card = 17) :
    I = S := by
  apply Finset.eq_of_subset_of_card_le hi
  rw [hI, hS]

theorem closed_neighbors {α : Type*} [DecidableEq α]
    (N S I : Finset α) (hI : I ⊆ S)
    (hS : (N ∩ S).card = 3) (h : (N ∩ I).card = 3) :
    N ∩ S ⊆ I := by
  have he : N ∩ I = N ∩ S := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1, hI (Finset.mem_inter.mp ha).2⟩
    · rw [hS, h]
  rw [← he]
  exact Finset.inter_subset_right

end MO364725.Resume.CubicSeventeenFinal
