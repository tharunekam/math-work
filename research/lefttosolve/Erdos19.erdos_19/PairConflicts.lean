import Mathlib

namespace W64.PairPalette

open Finset

/-- Count the conflicts of a given pair by its two endpoint pencils,
removing the pair itself from each. -/
theorem pair_conflict_card_le {V : Type*} [DecidableEq V] (S : Finset (Finset V))
    (u v : V) (edge : ({u,v} : Finset V) ∈ S) :
    (S.filter fun A => ({u,v} : Finset V) ≠ A ∧ (({u,v} : Finset V) ∩ A).Nonempty).card ≤
      (S.filter fun A => u ∈ A).card + (S.filter fun A => v ∈ A).card - 2 := by
  classical
  let U := S.filter fun A => u ∈ A
  let W := S.filter fun A => v ∈ A
  let e : Finset V := {u,v}
  have hu : e ∈ U := mem_filter.mpr ⟨edge, mem_insert_self _ _⟩
  have hv : e ∈ W := mem_filter.mpr ⟨edge, by simp [e]⟩
  have sub : (S.filter fun A => e ≠ A ∧ (e ∩ A).Nonempty) ⊆ U.erase e ∪ W.erase e := by
    intro A ha
    obtain ⟨hS, ne, w, hw⟩ := mem_filter.mp ha
    obtain ⟨p,hA⟩ := mem_inter.mp hw
    rcases mem_insert.mp p with h | h
    · exact mem_union_left _ (mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨hS,h ▸ hA⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨hS,(mem_singleton.mp h) ▸ hA⟩⟩)
  have bound := (card_le_card sub).trans (card_union_le (U.erase e) (W.erase e))
  rw [card_erase_of_mem hu,card_erase_of_mem hv] at bound
  have posU := card_pos.mpr ⟨e,hu⟩
  have posW := card_pos.mpr ⟨e,hv⟩
  change (S.filter fun A => e ≠ A ∧ (e ∩ A).Nonempty).card ≤ U.card + W.card - 2
  omega

/-- Reserving two different neighbors removes at least two available
conflicts from the outside of a designated subfamily. -/
theorem two_neighbors_removed {E : Type*} [DecidableEq E] (P C : Finset E)
    (N : E → Prop) [DecidablePred N] {a b : E} (ne : a ≠ b)
    (ap : a ∈ P) (bp : b ∈ P) (ac : a ∈ C) (bc : b ∈ C) (na : N a) (nb : N b) :
    ((P \ C).filter N).card + 2 ≤ (P.filter N).card := by
  let T := (P \ C).filter N
  have pairSub : ({a,b} : Finset E) ⊆ P.filter N := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · exact h.symm ▸ mem_filter.mpr ⟨ap,na⟩
    · exact (mem_singleton.mp h).symm ▸ mem_filter.mpr ⟨bp,nb⟩
  have reserve : Disjoint T {a,b} := by
    apply disjoint_left.mpr
    intro x hx hpair
    have out := (mem_sdiff.mp (mem_filter.mp hx).1).2
    rcases mem_insert.mp hpair with h | h
    · exact out (h.symm ▸ ac)
    · exact out ((mem_singleton.mp h).symm ▸ bc)
  have sub : T ∪ {a,b} ⊆ P.filter N := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    · exact pairSub h
  have count := card_le_card sub
  rwa [card_union_of_disjoint reserve, card_pair ne] at count

end W64.PairPalette
