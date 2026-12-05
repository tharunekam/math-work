import FleetHelpers.DictionaryBasis
import Mathlib.Data.List.Nodup

namespace FleetHelpers.PairDictionary

open Finset FleetHelpers.DictionaryBasis FleetHelpers.RegistrationBasis
open FleetHelpers.RegisteredLinks FleetHelpers.LinkGeometry FleetHelpers.MaskFamilies

private theorem words (n : Nat) {p : List Nat} :
    p ∈ pairs n ↔ ∃ a b : Fin n, a < b ∧ p = [a.val,b.val] := by
  constructor
  · intro hp
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨hb,hab⟩ := List.mem_filter.mp hb
    exact ⟨⟨a,List.mem_range.mp ha⟩,⟨b,List.mem_range.mp hb⟩,of_decide_eq_true hab,rfl⟩
  · rintro ⟨a,b,hab,rfl⟩
    exact List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt,
      List.mem_map.mpr ⟨b.val,List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt,decide_eq_true hab⟩,rfl⟩⟩

private theorem edge_word {n : Nat} (a b : Fin n) :
    asEdge n [a.val,b.val] = {a,b} := by
  ext z
  simp [asEdge,Fin.ext_iff]

private theorem word_nodup (n : Nat) : (pairs n).Nodup := by
  unfold pairs
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    apply List.Nodup.map _ (List.nodup_range.filter _)
    intro i j h
    simpa using h
  · apply List.nodup_range.imp
    intro i j hij x hx hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,eq⟩ := List.mem_map.mp hy
    apply hij
    exact (List.cons.inj eq).1.symm

theorem pair_rows_nodup (n : Nat) : (pairRows n).Nodup := by
  apply List.Nodup.map_on _ (word_nodup n)
  intro p hp q hq same
  obtain ⟨a,b,hab,rfl⟩ := (words n).mp hp
  obtain ⟨c,d,hcd,rfl⟩ := (words n).mp hq
  have h : ({a,b} : Finset (Fin n)) = {c,d} := by simpa only [edge_word] using same
  have ha : a = c ∨ a = d := by
    have t : a ∈ ({c,d} : Finset (Fin n)) := h ▸ mem_insert_self _ _
    simpa only [mem_insert,mem_singleton] using t
  have hb : b = c ∨ b = d := by
    have t : b ∈ ({c,d} : Finset (Fin n)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa only [mem_insert,mem_singleton] using t
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (lt_irrefl _ hab).elim
  · rfl
  · exact (lt_asymm hab hcd).elim
  · exact (lt_irrefl _ hab).elim

theorem pair_rows_table (n : Nat) :
    (pairRows n).toFinset = (univ : Finset (Fin n)).powersetCard 2 := by
  ext e
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨a,b,hab,rfl⟩ := (words n).mp hp
    rw [edge_word]
    exact mem_powersetCard.mpr ⟨subset_univ _,by simp [ne_of_lt hab]⟩
  · intro he
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    apply List.mem_toFinset.mpr
    rcases lt_or_gt_of_ne hab with small | large
    · exact List.mem_map.mpr ⟨[a.val,b.val],(words n).mpr ⟨a,b,small,rfl⟩,edge_word a b⟩
    · exact List.mem_map.mpr ⟨[b.val,a.val],(words n).mpr ⟨b,a,large,rfl⟩,
        (edge_word b a).trans (by rw [Finset.pair_comm])⟩

theorem basis (n : Nat) : Basis n :=
  basis_of_pair_table n (pair_rows_nodup n) (pair_rows_table n)

#print axioms basis
end FleetHelpers.PairDictionary
