import Mathlib

/-! Finite branching and pruning invariants for the cubic incidence census.
The exhaustive computation and physical label reduction are external. -/
namespace MO364725.Resume.CubicSixteen

theorem exact_three_choice {α : Type*} [DecidableEq α]
    (N S I O : Finset α) (hI : I ⊆ S) (hO : Disjoint O S)
    (h : (N ∩ S).card = 3) :
    ∃ T : Finset α, T ⊆ N ∧ T.card = 3 ∧ N ∩ I ⊆ T ∧
      Disjoint T O ∧ T ⊆ S ∧ Disjoint (N \ T) S := by
  refine ⟨N ∩ S, Finset.inter_subset_left, h, ?_, ?_,
    Finset.inter_subset_right, ?_⟩
  · intro a ha
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,
      hI (Finset.mem_inter.mp ha).2⟩
  · rw [Finset.disjoint_left]
    intro a ha ho
    exact (Finset.disjoint_left.mp hO) ho (Finset.mem_inter.mp ha).2
  · rw [Finset.disjoint_left]
    intro a ha hs
    exact (Finset.mem_sdiff.mp ha).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hs⟩)

theorem available_neighbors_bound {α : Type*} [DecidableEq α]
    (N S O : Finset α) (hO : Disjoint O S)
    (h : (N ∩ S).card = 3) : 3 ≤ (N \ O).card := by
  rw [← h]
  apply Finset.card_le_card
  intro a ha
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha).1,
    fun ho => (Finset.disjoint_left.mp hO) ho (Finset.mem_inter.mp ha).2⟩

theorem selected_neighbors_bound {α : Type*} [DecidableEq α]
    (N S I : Finset α) (hI : I ⊆ S)
    (h : (N ∩ S).card = 3) : (N ∩ I).card ≤ 3 := by
  rw [← h]
  apply Finset.card_le_card
  intro a ha
  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,
    hI (Finset.mem_inter.mp ha).2⟩

theorem size_cap {α : Type*} [DecidableEq α] (I S : Finset α)
    (hI : I ⊆ S) (hS : S.card = 16) : I.card ≤ 16 := by
  rw [← hS]
  exact Finset.card_le_card hI

theorem branch_count (selected available added : ℕ)
    (h : selected + added = 3) (ha : added ≤ available) :
    selected ≤ 3 ∧ 3 ≤ selected + available := by omega

#print axioms exact_three_choice
#print axioms available_neighbors_bound
#print axioms selected_neighbors_bound
#print axioms size_cap
#print axioms branch_count
end MO364725.Resume.CubicSixteen
