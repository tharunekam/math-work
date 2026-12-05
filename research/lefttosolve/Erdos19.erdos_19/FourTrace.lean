import Mathlib

open Finset

namespace W64.PairPalette

/-- If every pair cuts four specified blockers in half, record the set of
blocker indices incident with each point. Two disjoint pairs force every
point to meet at most two blockers. The only possible edges then correspond
to the three unordered complementary splits of four indices into two pairs. -/
theorem four_trace_bound {V : Type*} [DecidableEq V] (F : Finset (Finset V))
    (t : V → Finset (Fin 4)) (pair : ∀ e ∈ F, e.card = 2)
    (common : ∀ u v, u ≠ v → (t u ∩ t v).card ≤ 1)
    (across : ∀ u v, ({u,v} : Finset V) ∈ F → t v = univ \ t u)
    {a b : Finset V} (ha : a ∈ F) (hb : b ∈ F) (separated : Disjoint a b) :
    F.card ≤ 3 := by
  classical
  have bound (u : V) : (t u).card ≤ 2 := by
    have avoiding : ∃ e ∈ F, u ∉ e := by
      by_cases ua : u ∈ a
      · exact ⟨b,hb,fun h => disjoint_left.mp separated ua h⟩
      · exact ⟨a,ha,ua⟩
    obtain ⟨e,he,absent⟩ := avoiding
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (pair e he)
    have ux : u ≠ x := fun h => absent (h ▸ mem_insert_self _ _)
    have uy : u ≠ y := fun h => absent (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have split := across x y he
    have cover : t u ⊆ (t u ∩ t x) ∪ (t u ∩ t y) := by
      intro i hi
      by_cases hx : i ∈ t x
      · exact mem_union_left _ (mem_inter.mpr ⟨hi,hx⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hi,split ▸ mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩)
    have count := (card_le_card cover).trans (card_union_le _ _)
    have lx := common u x ux
    have ly := common u y uy
    omega
  have orient (e : Finset V) (he : e ∈ F) :
      ∃ p : V × V, e = {p.1,p.2} ∧ 0 ∈ t p.1 ∧ t p.2 = univ \ t p.1 := by
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (pair e he)
    have split := across x y he
    by_cases hz : 0 ∈ t x
    · exact ⟨(x,y),rfl,hz,split⟩
    · exact ⟨(y,x),Finset.pair_comm _ _,split ▸ mem_sdiff.mpr ⟨mem_univ _,hz⟩,
        across y x (by rwa [Finset.pair_comm y x])⟩
  let ends (e : F) : V × V := (orient e.val e.property).choose
  have spec (e : F) : e.val = {(ends e).1,(ends e).2} ∧
      0 ∈ t (ends e).1 ∧ t (ends e).2 = univ \ t (ends e).1 :=
    (orient e.val e.property).choose_spec
  have counts (e : F) : (t (ends e).1).card = 2 ∧ (t (ends e).2).card = 2 := by
    have sum := card_sdiff_add_card_eq_card (subset_univ (t (ends e).1))
    rw [← (spec e).2.2] at sum
    have four : (univ : Finset (Fin 4)).card = 4 := by decide
    have l := bound (ends e).1
    have r := bound (ends e).2
    omega
  have point {u v : V} (large : (t u).card = 2) (eqn : t u = t v) : u = v := by
    by_contra ne
    have cap := common u v ne
    rw [← eqn, inter_self, large] at cap
    omega
  let patterns := (univ : Finset (Finset (Fin 4))).filter (fun s => 0 ∈ s ∧ s.card = 2)
  have count : patterns.card = 3 := by decide
  have cap : (univ : Finset F).card ≤ patterns.card := by
    apply card_le_card_of_injOn (fun e : F => t (ends e).1)
    · intro e _
      exact mem_filter.mpr ⟨mem_univ _,(spec e).2.1,(counts e).1⟩
    · intro e _ f _ h
      change t (ends e).1 = t (ends f).1 at h
      have l := point (counts e).1 h
      have r : (ends e).2 = (ends f).2 := by
        apply point (counts e).2
        rw [(spec e).2.2,(spec f).2.2,h]
      apply Subtype.ext
      rw [(spec e).1,(spec f).1,l,r]
  simpa only [card_univ,Fintype.card_coe,count] using cap

end W64.PairPalette
