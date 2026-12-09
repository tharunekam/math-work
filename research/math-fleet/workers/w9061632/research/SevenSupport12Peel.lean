import SixSupport12Isolated
import E19SmallCore

namespace E19Twelve
open scoped BigOperators

/-- In a twelve-point hard seven-block family, one can delete a block,
exposing a point unique to it and leaving six pairwise meeting blocks on
at most eleven points. -/
theorem seven_support_twelve_peel (F : Finset (Finset (Fin 13)))
    (seven : F.card = 7) (support : (F.biUnion id).card = 12)
    (sizes : ∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5)
    (linear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (budget : ∑ b ∈ F, E19PairBudget.cost b ≤ 23)
    (hard : ¬ ∃ c : F → Fin 5, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ C ⊆ F, ∃ a ∈ F, a ∉ C ∧ insert a C = F ∧ C.card = 6 ∧
      (C.biUnion id).card ≤ 11 ∧
      (∀ b ∈ C, ∀ d ∈ C, b ≠ d → (b ∩ d).Nonempty) ∧
      ∃ p ∈ a, p ∉ C.biUnion id := by
  classical
  obtain ⟨C,sub,six,clique⟩ := E19SmallCore.six_meeting_blocks F (Or.inr seven) hard
  have unionSub : C.biUnion id ⊆ F.biUnion id := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨b,sub hb,hx⟩
  have count := Finset.card_le_card unionSub
  have small : (C.biUnion id).card ≤ 11 := by
    by_contra! h
    have whole := spanning_six_isolated F C sub six (by omega) sizes linear clique budget
    have := congrArg Finset.card whole
    omega
  have witness : ∃ p ∈ F.biUnion id, p ∉ C.biUnion id := by
    by_contra! none
    have back : F.biUnion id ⊆ C.biUnion id := fun _ hx => none _ hx
    have := Finset.card_le_card back
    omega
  obtain ⟨p,hp,outside⟩ := witness
  obtain ⟨a,ha,inA⟩ := Finset.mem_biUnion.mp hp
  have fresh : a ∉ C := fun present => outside (Finset.mem_biUnion.mpr ⟨a,present,inA⟩)
  have insertSub : insert a C ⊆ F := Finset.insert_subset_iff.mpr ⟨ha,sub⟩
  have cnt : (insert a C).card = 7 := by simp [fresh,six]
  exact ⟨C,sub,a,ha,fresh,Finset.eq_of_subset_of_card_le insertSub (by omega),
    six,small,clique,p,inA,outside⟩

#print axioms seven_support_twelve_peel
end E19Twelve
