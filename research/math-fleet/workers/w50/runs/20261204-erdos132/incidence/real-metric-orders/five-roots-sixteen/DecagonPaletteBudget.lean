import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.DecagonObserverLaw

theorem ten_lengths {α : Type*} [DecidableEq α] (old first second : Finset α)
    (oldSize : old.card = 4) (firstSize : first.card = 5)
    (secondSize : second.card = 5)
    (firstHit : (first ∩ old).card ≤ 1) (secondHit : (second ∩ old).card ≤ 1)
    (affine : (first ∩ second).card ≤ 3)
    (oldPair : 0 < (first ∩ old).card → 0 < (second ∩ old).card →
       ((first \ old) ∩ (second \ old)).card ≤ 1) :
    10 ≤ (old ∪ first ∪ second).card := by
  classical
  let A := first \ old
  let B := second \ old
  have sizeA : A.card + (first ∩ old).card = first.card :=
    Finset.card_sdiff_add_card_inter first old
  have sizeB : B.card + (second ∩ old).card = second.card :=
    Finset.card_sdiff_add_card_inter second old
  have contained : A ∩ B ⊆ first ∩ second := by
    intro x hx
    obtain ⟨hxA,hxB⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxA).1,(Finset.mem_sdiff.mp hxB).1⟩
  have ab : (A ∩ B).card ≤ 3 := (Finset.card_le_card contained).trans affine
  have d : Disjoint old (A ∪ B) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxU
    rcases Finset.mem_union.mp hxU with left | right
    · exact (Finset.mem_sdiff.mp left).2 hx
    · exact (Finset.mem_sdiff.mp right).2 hx
  have same : old ∪ first ∪ second = old ∪ (A ∪ B) := by
    ext x
    simp only [A,B,Finset.mem_union,Finset.mem_sdiff]
    tauto
  have count := Finset.card_union_add_card_inter A B
  rw [same,Finset.card_union_of_disjoint d,oldSize]
  by_cases f : 0 < (first ∩ old).card
  · by_cases s : 0 < (second ∩ old).card
    · have smaller : (A ∩ B).card ≤ 1 := oldPair f s
      omega
    · omega
  · omega

end Erdos132.DecagonObserverLaw

#print axioms Erdos132.DecagonObserverLaw.ten_lengths
