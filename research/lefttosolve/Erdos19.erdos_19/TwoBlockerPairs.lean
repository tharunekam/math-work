import Mathlib

open Finset

namespace W64.PairPalette

/-- A pair joining the two exclusive parts of a pair of heavy supports. -/
def crossing {V : Type*} [DecidableEq V] (B C e : Finset V) : Prop :=
  ∃ u ∈ B \ C, ∃ v ∈ C \ B, e = {u,v}

/-- A pair from the common point of two supports to their exterior. -/
def exteriorSpoke {V : Type*} [DecidableEq V] (B C e : Finset V) : Prop :=
  ∃ u ∈ B ∩ C, ∃ v ∉ B ∪ C, e = {u,v}

theorem two_transversal_pair {V : Type*} [DecidableEq V] {B C e : Finset V}
    (pair : e.card = 2) (hitB : (e ∩ B).card = 1) (hitC : (e ∩ C).card = 1) :
    crossing B C e ∨ exteriorSpoke B C e := by
  classical
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp pair
  have complement (D : Finset V) (hit : (({u,v} : Finset V) ∩ D).card = 1) :
      v ∈ D ↔ u ∉ D := by
    constructor
    · intro vd ud
      exact ne (card_le_one.mp hit.le u (mem_inter.mpr ⟨by simp,ud⟩) v (mem_inter.mpr ⟨by simp,vd⟩))
    · intro ud
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (({u,v} : Finset V) ∩ D).card by omega)
      rcases mem_inter.mp hw with ⟨edge,wd⟩
      rcases mem_insert.mp edge with h | h
      · exact (ud (h ▸ wd)).elim
      · exact (mem_singleton.mp h) ▸ wd
  have flipB := complement B hitB
  have flipC := complement C hitC
  by_cases ub : u ∈ B <;> by_cases uc : u ∈ C
  · exact Or.inr ⟨u,mem_inter.mpr ⟨ub,uc⟩,v,fun h => (mem_union.mp h).elim
      (fun vb => flipB.mp vb ub) (fun vc => flipC.mp vc uc),rfl⟩
  · exact Or.inl ⟨u,mem_sdiff.mpr ⟨ub,uc⟩,v,mem_sdiff.mpr ⟨flipC.mpr uc,fun vb => flipB.mp vb ub⟩,rfl⟩
  · exact Or.inl ⟨v,mem_sdiff.mpr ⟨flipB.mpr ub,fun vc => flipC.mp vc uc⟩,u,
      mem_sdiff.mpr ⟨uc,ub⟩,Finset.pair_comm _ _⟩
  · exact Or.inr ⟨v,mem_inter.mpr ⟨flipB.mpr ub,flipC.mpr uc⟩,u,
      fun h => (mem_union.mp h).elim ub uc,Finset.pair_comm _ _⟩

theorem crossing_disjoint_spoke {V : Type*} [DecidableEq V] {B C e f : Finset V}
    (cross : crossing B C e) (spoke : exteriorSpoke B C f) : Disjoint e f := by
  obtain ⟨u,hu,v,hv,rfl⟩ := cross
  obtain ⟨x,hx,y,hy,rfl⟩ := spoke
  obtain ⟨ub,uc⟩ := mem_sdiff.mp hu
  obtain ⟨vc,vb⟩ := mem_sdiff.mp hv
  obtain ⟨xb,xc⟩ := mem_inter.mp hx
  refine disjoint_left.mpr ?_
  intro z h₁ h₂
  simp only [mem_insert, mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with eqn | eqn
  · exact uc (by rwa [eqn])
  · apply hy
    rw [← eqn]
    exact mem_union_left C ub
  · exact vb (by rwa [eqn])
  · apply hy
    rw [← eqn]
    exact mem_union_right B vc

theorem spoke_intersection {V : Type*} [DecidableEq V] {B C e f : Finset V}
    (linear : (B ∩ C).card ≤ 1) (first : exteriorSpoke B C e) (second : exteriorSpoke B C f) :
    (e ∩ f).Nonempty := by
  obtain ⟨u,hu,v,_,rfl⟩ := first
  obtain ⟨x,hx,y,_,rfl⟩ := second
  have same := card_le_one.mp linear u hu x hx
  exact ⟨u,mem_inter.mpr ⟨mem_insert_self _ _,same ▸ mem_insert_self _ _⟩⟩

end W64.PairPalette
