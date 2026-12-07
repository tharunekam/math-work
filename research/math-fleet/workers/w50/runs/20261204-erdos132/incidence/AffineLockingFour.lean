import AffineLockingSix
import PopularPinnedDistance
import CommonRadiusDirections

namespace Erdos132.AffineLockingFour

open Finset Erdos132.CollinearRare Erdos132.AffineLockingWitness
open Erdos132.AffineEqualityRigidity (displacement squared)
open Erdos132.AffineLockingSix (wedge six_sites)
open Erdos132.PinnedIncidences (neighbors)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

theorem transverse (o a b : Plane) (ne : a≠b) (mid : o+o≠a+b)
    (distance : dist o a=dist o b) : wedge (o,a) (o,b)≠0 :=
  CommonRadiusDirections.transverse o a b ne mid distance

/-- Below the half threshold, a set containing no nontrivial three-term
arithmetic progression has a single radius and a single center yielding a
four-site certificate for the physical Gram matrix. -/
theorem four_sites (A : Finset Plane) (few : (rareDistances A).card<A.card/2)
    (free : ∀ o ∈ A, ∀ a ∈ A, ∀ b ∈ A, a≠b → o+o≠a+b) :
    ∃ B ⊆ A, B.card≤4 ∧ ∃ o a b c : Plane,
      Valid B ((o,b),(o,a)) ∧ Valid B ((o,c),(o,a)) ∧
      determinant ((o,b),(o,a)) ((o,c),(o,a))≠0 := by
  classical
  obtain ⟨o,ho,d,big⟩ := PopularPinnedDistance.three_neighbors A few
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp big
  have data (p : Plane) (hp : p ∈ neighbors A o d) :
      p ∈ A ∧ o≠p ∧ (o,p) ∈ A.offDiag ∧ dist o p=d := by
    obtain ⟨er,length⟩ := mem_filter.mp hp
    obtain ⟨diff,pA⟩ := mem_erase.mp er
    exact ⟨pA,diff.symm,mem_offDiag.mpr ⟨ho,pA,diff.symm⟩,length⟩
  obtain ⟨aA,oa,ea,da⟩ := data a ha
  obtain ⟨bA,ob,eb,db⟩ := data b hb
  obtain ⟨cA,oc,ec,dc⟩ := data c hc
  have wab := transverse o a b ab (free o ho a aA b bA ab) (da.trans db.symm)
  have wac := transverse o a c ac (free o ho a aA c cA ac) (da.trans dc.symm)
  have wbc := transverse o b c bc (free o ho b bA c cA bc) (db.trans dc.symm)
  obtain ⟨_,_,_,_,_,independent⟩ := six_sites (o,a) (o,b) (o,c) ea eb ec
    (da.trans db.symm) (da.trans dc.symm) wab wac wbc
  let B : Finset Plane := {o,a,b,c}
  have sub : B ⊆ A := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with h | h | h | h
    · simpa only [h] using ho
    · simpa only [h] using aA
    · simpa only [h] using bA
    · simpa only [h] using cA
  have org : o ∈ B := by simp [B]
  have e₁ : (o,a) ∈ B.offDiag := mem_offDiag.mpr ⟨org,by simp [B],oa⟩
  have e₂ : (o,b) ∈ B.offDiag := mem_offDiag.mpr ⟨org,by simp [B],ob⟩
  have e₃ : (o,c) ∈ B.offDiag := mem_offDiag.mpr ⟨org,by simp [B],oc⟩
  exact ⟨B,sub,card_le_four,o,a,b,c,⟨e₂,e₁,db.trans da.symm⟩,
    ⟨e₃,e₁,dc.trans da.symm⟩,independent⟩

end Erdos132.AffineLockingFour

#print axioms Erdos132.AffineLockingFour.four_sites
