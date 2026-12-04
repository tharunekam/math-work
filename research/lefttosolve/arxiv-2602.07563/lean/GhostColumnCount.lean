import GhostColumnShare

noncomputable section
open scoped BigOperators

namespace WastlundGhostColumnCount
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem insertCount (d : ℕ) (b : C) (f : Finset C → ℂ) :
    (∑ S ∈ (Finset.univ : Finset C).powersetCard d,
      if b∉S then f (insert b S) else 0) =
      WastlundGhostColumnShare.marked (d+1) f b := by
  classical
  unfold WastlundGhostColumnShare.marked
  rw [←Finset.sum_filter,←Finset.sum_filter]
  apply Finset.sum_bij (fun S _ => insert b S)
  · intro S hS
    obtain ⟨hc,hb⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_insert_of_notMem hb,(Finset.mem_powersetCard.mp hc).2]⟩,Finset.mem_insert_self _ _⟩
  · intro S hS T hT he
    simpa only [Finset.erase_insert (Finset.mem_filter.mp hS).2,
      Finset.erase_insert (Finset.mem_filter.mp hT).2] using congrArg (fun E : Finset C => E.erase b) he
  · intro T hT
    obtain ⟨hc,hb⟩ := Finset.mem_filter.mp hT
    refine ⟨T.erase b,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,
      Finset.notMem_erase _ _⟩,Finset.insert_erase hb⟩
    rw [Finset.card_erase_of_mem hb,(Finset.mem_powersetCard.mp hc).2]
    simp
  · intro _ _
    rfl

theorem sumEdge (d : ℕ) (b : C) (z : ℂ) (M D L : Finset C → ℂ)
    (h : ∀ S : Finset C, S.card=d → M S-D S = if b∉S then z*L (insert b S) else 0) :
    (∑ S ∈ (Finset.univ : Finset C).powersetCard d,M S) -
    (∑ S ∈ (Finset.univ : Finset C).powersetCard d,D S) =
    z * WastlundGhostColumnShare.marked (d+1) L b := by
  classical
  rw [←Finset.sum_sub_distrib,←insertCount,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [h S (Finset.mem_powersetCard.mp hS).2]
  split_ifs <;> simp

end WastlundGhostColumnCount

#print axioms WastlundGhostColumnCount.sumEdge
