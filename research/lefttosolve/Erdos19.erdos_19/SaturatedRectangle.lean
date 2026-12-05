import CrossPalette
import TwoBlockerPairs

namespace W64.PairPalette

open Finset

private theorem crossing_pencil_subset {n : ℕ} (S : Finset (Finset (Fin n)))
    (pair : ∀ e ∈ S, e.card = 2) (D : Finset (Fin n))
    (meets : ∀ e ∈ S, (e ∩ D).Nonempty) {u : Fin n} (outside : u ∉ D) :
    S.filter (fun a => u ∈ a) ⊆ D.image (fun w => ({u,w} : Finset (Fin n))) := by
  intro e he
  obtain ⟨inS,ue⟩ := mem_filter.mp he
  obtain ⟨v,_,shape⟩ := pair_with_endpoint (pair e inS) ue
  obtain ⟨w,hw⟩ := meets e inS
  obtain ⟨we,wd⟩ := mem_inter.mp hw
  rw [shape,mem_insert,mem_singleton] at we
  rcases we with h | h
  · exact (outside (h ▸ wd)).elim
  · exact mem_image.mpr ⟨v,h ▸ wd,shape.symm⟩

/-- In a nonempty crossing family, if every edge's list is too short for
greedy deletion then both transversals are disjoint and every cross-pair occurs. -/
theorem saturated_cross_rectangle {n : ℕ} (S H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (nonempty : S.Nonempty)
    (pair : ∀ e ∈ S, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ a ∈ S ∪ H, ∀ b ∈ S ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    {B C : Finset (Fin n)} (hB : B ∈ H) (hC : C ∈ H)
    (cross : ∀ e ∈ S, crossing B C e)
    (stuck : ∀ u ∈ B \ C, ∀ v ∈ C \ B, ({u,v} : Finset (Fin n)) ∈ S →
      (supportList H c {u,v}).card ≤ (S.filter fun e => u ∈ e).card +
        (S.filter fun e => v ∈ e).card - 2) :
    Disjoint B C ∧ ∀ u ∈ B, ∀ v ∈ C, ({u,v} : Finset (Fin n)) ∈ S := by
  classical
  have hits (e) (he : e ∈ S) : (e ∩ B).Nonempty ∧ (e ∩ C).Nonempty := by
    obtain ⟨u,hu,v,hv,rfl⟩ := cross e he
    exact ⟨⟨u,mem_inter.mpr ⟨by simp,(mem_sdiff.mp hu).1⟩⟩,
      v,mem_inter.mpr ⟨by simp,(mem_sdiff.mp hv).1⟩⟩
  have cover (u : Fin n) (D : Finset (Fin n))
      (sub : S.filter (fun a => u ∈ a) ⊆ D.image (fun w => ({u,w} : Finset (Fin n))))
      (full : D.card ≤ (S.filter fun a => u ∈ a).card) : ∀ w ∈ D, ({u,w} : Finset (Fin n)) ∈ S := by
    have eqn := eq_of_subset_of_card_le sub (card_image_le.trans full)
    intro w hw
    have live : ({u,w} : Finset (Fin n)) ∈ S.filter (fun a => u ∈ a) := by
      rw [eqn]
      exact mem_image.mpr ⟨w,hw,rfl⟩
    exact (mem_filter.mp live).1
  have filled (u v : Fin n) (hu : u ∈ B \ C) (hv : v ∈ C \ B)
      (edge : ({u,v} : Finset (Fin n)) ∈ S) :
      (∀ w ∈ C, ({u,w} : Finset (Fin n)) ∈ S) ∧ (∀ z ∈ B, ({z,v} : Finset (Fin n)) ∈ S) := by
    have left := crossing_pencil_subset S pair C (fun e he => (hits e he).2) (mem_sdiff.mp hu).2
    have right := crossing_pencil_subset S pair B (fun e he => (hits e he).1) (mem_sdiff.mp hv).2
    have du := (card_le_card left).trans card_image_le
    have dv := (card_le_card right).trans card_image_le
    have ux := heavy_pair_incidence_at_blocker S H pair large linear hB (mem_sdiff.mp hu).1
    have vx := heavy_pair_incidence_at_blocker S H pair large linear hC (mem_sdiff.mp hv).1
    have pu : 0 < (S.filter fun a => u ∈ a).card :=
      card_pos.mpr ⟨{u,v}, mem_filter.mpr ⟨edge, by simp⟩⟩
    have pv : 0 < (S.filter fun a => v ∈ a).card :=
      card_pos.mpr ⟨{u,v}, mem_filter.mpr ⟨edge, by simp⟩⟩
    have cu : (heavyColors H c u).card ≤ (H.filter fun a => u ∈ a).card := card_image_le
    have cv : (heavyColors H c v).card ≤ (H.filter fun a => v ∈ a).card := card_image_le
    have blocked := card_union_le (heavyColors H c u) (heavyColors H c v)
    have total := card_sdiff_add_card_eq_card (subset_univ (heavyColors H c u ∪ heavyColors H c v))
    simp only [card_univ,Fintype.card_fin] at total
    have bound := stuck u hu v hv edge
    rw [supportList_pair,pairList] at bound
    refine ⟨cover u C left (by omega), ?_⟩
    intro z hz
    rw [Finset.pair_comm]
    exact cover v B right (by omega) z hz
  obtain ⟨e,he⟩ := nonempty
  obtain ⟨u,hu,v,hv,rfl⟩ := cross e he
  have row := (filled u v hu hv he).1
  have dis : Disjoint B C := by
    apply disjoint_left.mpr
    intro w wb wc
    have edge := row w wc
    have ne : u ≠ w := fun h => (mem_sdiff.mp hu).2 (h.symm ▸ wc)
    have different : ({u,w} : Finset (Fin n)) ≠ B := by
      intro eqn
      have small := pair _ edge
      have big := large B hB
      rw [eqn] at small
      omega
    have cap := linear _ (mem_union_left H edge) B (mem_union_right S hB) different
    exact ne (card_le_one.mp cap u (mem_inter.mpr ⟨by simp,(mem_sdiff.mp hu).1⟩)
      w (mem_inter.mpr ⟨by simp,wb⟩))
  refine ⟨dis, ?_⟩
  intro z hz w hw
  have wh : w ∈ C \ B := mem_sdiff.mpr ⟨hw,fun wb => disjoint_left.mp dis wb hw⟩
  exact (filled u w hu wh (row w hw)).2 z hz

end W64.PairPalette
