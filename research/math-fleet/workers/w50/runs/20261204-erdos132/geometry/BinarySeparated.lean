import CongruenceDiameter
import DyadicRare

namespace Erdos132.BinarySeparated

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- Any binary partition recognized by the realized length provides a
cross-part rare label and a different within-part rare label. -/
theorem witnesses (A : Finset Plane) (tag : Plane → Bool) (internal : ℝ → Prop)
    (detect : ∀ p∈A, ∀ q∈A, p≠q → (internal (dist p q) ↔ tag p=tag q))
    (same : ∃ p∈A, ∃ q∈A, p≠q ∧ tag p=tag q)
    (cross : ∃ p∈A, ∃ q∈A, tag p≠tag q) :
    ∃ i∈rareDistances A, ∃ j∈rareDistances A, internal i ∧ ¬internal j := by
  classical
  obtain ⟨i,hi,ii⟩ := CongruenceDiameter.exists_rare_of_collision A tag internal detect same
  let D := A.offDiag.image fun e => dist e.1 e.2
  let J := D.filter fun d => ¬internal d
  obtain ⟨x,hx,y,hy,diff⟩ := cross
  have member (a : Plane) (ha : a∈A) (b : Plane) (hb : b∈A)
      (neq : tag a≠tag b) : dist a b∈J := by
    have ab : a≠b := fun h => neq (congrArg tag h)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,ab⟩,rfl⟩,
      fun h => neq ((detect a ha b hb ab).mp h)⟩
  have nonempty : J.Nonempty := ⟨dist x y,member x hx y hy diff⟩
  let j := J.max' nonempty
  obtain ⟨hd,not_internal⟩ := mem_filter.mp (max'_mem J nonempty)
  have pos : 0<j := by
    obtain ⟨⟨a,b⟩,hab,e⟩ := mem_image.mp hd
    change dist a b=j at e
    exact e ▸ dist_pos.mpr (mem_offDiag.mp hab).2.2
  have upper (a : Plane) (ha : a∈A) (b : Plane) (hb : b∈A)
      (_ : (():Unit)=()) (different : tag a≠tag b) : dist a b≤j :=
    le_max' J _ (member a ha b hb different)
  have global (a : Plane) (ha : a∈A) (b : Plane) (hb : b∈A) (e : dist a b=j) :
      (():Unit)=() ∧ tag a≠tag b := by
    have ab : a≠b := dist_pos.mp (by rwa [e])
    refine ⟨rfl,?_⟩
    intro same_tag
    have h := (detect a ha b hb ab).mpr same_tag
    rw [e] at h
    exact not_internal h
  have bound := DyadicRare.block_bound A (fun _ => ()) tag j pos upper global
  exact ⟨i,hi,j,mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,bound⟩,ii,not_internal⟩

theorem two_rare (A : Finset Plane) (tag : Plane → Bool) (internal : ℝ → Prop)
    (detect : ∀ p∈A, ∀ q∈A, p≠q → (internal (dist p q) ↔ tag p=tag q))
    (same : ∃ p∈A, ∃ q∈A, p≠q ∧ tag p=tag q)
    (cross : ∃ p∈A, ∃ q∈A, tag p≠tag q) : 2≤(rareDistances A).card := by
  obtain ⟨i,hi,j,hj,yes,no⟩ := witnesses A tag internal detect same cross
  have ne : i≠j := fun h => no (h ▸ yes)
  have large := one_lt_card.mpr ⟨i,hi,j,hj,ne⟩
  omega

#print axioms witnesses
#print axioms two_rare
end Erdos132.BinarySeparated
