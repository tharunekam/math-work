import Regular15SubsetWitnesses
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.RegularFifteenCoreCounts

open Quartic
open scoped Classical

theorem shapesChecked (i : Fin 15) : shapePair i.val=true := by
  fin_cases i <;> first | exact shape_0 | exact shape_1 | exact shape_2 | exact shape_3 |
    exact shape_4 | exact shape_5 | exact shape_6 | exact shape_7 | exact shape_8 | exact shape_9 |
    exact shape_10 | exact shape_11 | exact shape_12 | exact shape_13 | exact shape_14

private theorem sublist_comb {l L : List Nat} (h : l.Sublist L) : l∈combinations L l.length := by
  induction L generalizing l with
  | nil => cases h;simp [combinations]
  | cons u us ih =>
    cases l with
    | nil => simp [combinations]
    | cons v vs =>
      cases h with
      | cons _ h =>
        exact List.mem_append_right _ (ih h)
      | cons_cons _ h =>
        exact List.mem_append_left _ (List.mem_map.mpr ⟨vs,ih h,rfl⟩)

private theorem choose_mask {k : ℕ} (kinds : k=4 ∨ k=6) (l : List ℕ)
    (sub : l.Sublist (List.range 15)) (card : l.length=k) :
    ∃mask∈shapeMasks k,∀w∈oldOffsets mask,w∈pairLabels l := by
  cases l with
  | nil => simp only [List.length_nil] at card;omega
  | cons a as =>
    have first : a<15 := List.mem_range.mp (sub.subset (List.mem_cons_self ..))
    have ord : (a::as).Pairwise (·<·) := List.Pairwise.sublist sub (by decide)
    have newer : as.filter (fun j => decide (a<j))=as :=
      List.filter_eq_self.mpr (fun _ hj => decide_eq_true (List.rel_of_pairwise_cons ord hj))
    have tail : as.Sublist (standardTail a) := by
      have reduced := List.Sublist.filter (fun j => decide (a<j)) (List.sublist_of_cons_sublist sub)
      simpa only [newer,standardTail] using reduced
    have sz : as.length=k-1 := by simp only [List.length_cons] at card;omega
    have inComb := sublist_comb tail
    rw [sz] at inComb
    have pair := Bool.and_eq_true_iff.mp (shapesChecked ⟨a,first⟩)
    have checked : shapesAt a k=true := by
      rcases kinds with rfl|rfl
      · exact pair.1
      · exact pair.2
    obtain ⟨m,hm,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked as inComb)
    refine ⟨m,hm,fun w hw => ?_⟩
    simpa using List.all_eq_true.mp h w hw

/-- The computer chooses a mask. Each bit selected by the mask is backed
by an actual ordered pair of occupied residues in the original set. -/
theorem witnessed_mask {T : Finset ℕ} (bounded : T⊆Finset.range 15) {k : ℕ}
    (kinds : k=4 ∨ k=6) (large : k≤T.card) :
    ∃mask∈shapeMasks k,∀w∈oldOffsets mask,∃i∈T,∃j∈T,j<i ∧
      w=(old[min (i-j) (15-(i-j))-1]?).getD (constant 0) := by
  classical
  obtain ⟨S,small,size⟩ := Finset.exists_subset_card_eq large
  let l := (List.range 15).filter (fun i => decide (i∈S))
  have sub : l.Sublist (List.range 15) := List.filter_sublist
  have char {i : ℕ} : i∈l ↔ i∈S := by
    constructor
    · intro h
      exact of_decide_eq_true (List.mem_filter.mp h).2
    · intro h
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (Finset.mem_range.mp (bounded (small h))),decide_eq_true h⟩
  have same : l.toFinset=S := by ext i;simpa only [List.mem_toFinset] using (char (i:=i))
  have nd : l.Nodup := List.Pairwise.sublist sub (by decide)
  have len : l.length=k := by rw [←List.toFinset_card_of_nodup nd,same,size]
  obtain ⟨m,hm,witness⟩ := choose_mask kinds l sub len
  refine ⟨m,hm,?_⟩
  intro w hw
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp (witness w hw)
  obtain ⟨j,hj,e⟩ := List.mem_map.mp h
  obtain ⟨jl,lt⟩ := List.mem_filter.mp hj
  exact ⟨i,small (char.mp hi),j,small (char.mp jl),of_decide_eq_true lt,e.symm⟩

#print axioms witnessed_mask

end Erdos132.RegularFifteenCoreCounts
