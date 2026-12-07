import IntegralAnchorMasks
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos132.IntegralSpokeAlternatives

open Finset
open scoped Classical

theorem count_filter (f : ℕ → Bool) :
    (List.range 9).countP f=((Finset.range 9).filter fun i => f i=true).card := by
  rw [List.countP_eq_length_filter]
  let a := (List.range 9).filter f
  have same : a.toFinset=(Finset.range 9).filter (fun i => f i=true) := by
    ext i
    simp [a]
  rw [←same]
  exact (List.toFinset_card_of_nodup (List.nodup_range.filter f)).symm

private theorem increasing {T : Finset ℕ} (h : 2<T.card) :
    ∃ i∈T,∃ j∈T,∃ k∈T,i<j ∧ j<k := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
  have arrange (a b c : ℕ) (ha : a∈T) (hb : b∈T) (hc : c∈T)
      (ab : a<b) (ac : a≠c) (bc : b≠c) : ∃ i∈T,∃ j∈T,∃ k∈T,i<j ∧ j<k := by
    rcases lt_or_gt_of_ne ac with before | after
    · rcases lt_or_gt_of_ne bc with forward | back
      · exact ⟨a,ha,b,hb,c,hc,ab,forward⟩
      · exact ⟨a,ha,c,hc,b,hb,before,back⟩
    · exact ⟨c,hc,a,ha,b,hb,after,ab⟩
  rcases lt_or_gt_of_ne ab with forward | back
  · exact arrange a b c ha hb hc forward ac bc
  · exact arrange b a c hb ha hc back bc ac

/-- A fresh singleton among the nine spokes leaves one additional position
available for old radii. If a fresh radius has higher degree, it provides a
canonically ordered equal-radius triple. -/
theorem split {α : Type*} [DecidableEq α] (radius : ℕ → α) (old fresh : Finset α) (special : α)
    (marked : special∈fresh) (sing : ((range 9).filter fun i => radius i=special).card≤1)
    (labels : ∀ i<9,radius i∈old ∨ radius i∈fresh)
    (k : ℕ) (palette : k=5 ∨ k=6) (room : fresh.card≤7-k) :
    (∃ i j h : ℕ,i<j ∧ j<h ∧ h<9 ∧ radius i=radius j ∧ radius i=radius h) ∨
    9-2*(7-k)+1≤(List.range 9).countP (fun i => decide (radius i∈old)) := by
  classical
  let S := Finset.range 9
  let E := S.filter fun i => radius i∈old
  let F := S \ E
  let fiber := fun t : α => S.filter fun i => radius i=t
  by_cases many : ∃ t∈fresh,2<(fiber t).card
  · obtain ⟨t,_ht,many⟩ := many
    obtain ⟨i,hi,j,hj,h,hh,ij,jh⟩ := increasing many
    obtain ⟨_,ri⟩ := mem_filter.mp hi
    obtain ⟨_,rj⟩ := mem_filter.mp hj
    obtain ⟨ph,rh⟩ := mem_filter.mp hh
    exact Or.inl ⟨i,j,h,ij,jh,mem_range.mp ph,ri.trans rj.symm,ri.trans rh.symm⟩
  · right
    have outside (i : ℕ) (hi : i∈F) : radius i∈fresh := by
      obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
      exact (labels i (mem_range.mp hin)).resolve_left (fun e => hout (mem_filter.mpr ⟨hin,e⟩))
    have each : ∀ t∈fresh,(F.filter (fun i => radius i=t)).card≤(if t=special then 1 else 2) := by
      intro t ht
      have sub : F.filter (fun i => radius i=t)⊆fiber t := by
        intro i hi
        have h := mem_filter.mp hi
        exact mem_filter.mpr ⟨(mem_sdiff.mp h.1).1,h.2⟩
      by_cases e : t=special
      · subst t
        simp only [if_pos rfl]
        exact (card_le_card sub).trans sing
      · rw [if_neg e]
        exact (card_le_card sub).trans (Nat.le_of_not_gt (fun high => many ⟨t,ht,high⟩))
    have used : F.card ≤ ∑ t∈fresh,(if t=special then 1 else 2) := calc
      _ = ∑ t∈fresh,(F.filter fun i => radius i=t).card := card_eq_sum_card_fiberwise outside
      _ ≤ _ := sum_le_sum each
    have covered (t : α) (ht : t∈fresh.erase special) : (if t=special then 1 else 2 : ℕ)=2 :=
      if_neg (mem_erase.mp ht).1
    have erased : (∑ t∈fresh.erase special,(if t=special then 1 else 2 : ℕ)) =
        (fresh.erase special).card*2 := by
      calc
        _ = ∑ _t∈fresh.erase special,2 := Finset.sum_congr rfl covered
        _ = _ := by simp
    have sumEq := sum_erase_add fresh (fun t : α => if t=special then (1:ℕ) else 2) marked
    rw [erased,if_pos rfl] at sumEq
    have cut := card_erase_add_one marked
    have partition := card_sdiff_add_card_eq_card (show E⊆S from filter_subset _ _)
    rw [count_filter]
    have oldCard : ((range 9).filter (fun i => decide (radius i∈old)=true)).card=E.card := by
      simp [E,S]
    rw [oldCard]
    change F.card+E.card=9 at partition
    rcases palette with rfl|rfl <;> omega

end Erdos132.IntegralSpokeAlternatives
#print axioms Erdos132.IntegralSpokeAlternatives.count_filter
#print axioms Erdos132.IntegralSpokeAlternatives.split
