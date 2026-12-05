import TriangleLists
import PairIntersections

namespace W64.PairPalette

open Finset

/-- Keep the full size of one heavy support in the incidence budget at a point. -/
theorem heavy_pair_incidence_at_blocker {n : ℕ} (P H : Finset (Finset (Fin n)))
    (pair : ∀ a ∈ P, a.card = 2) (large : ∀ a ∈ H, 3 ≤ a.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    {B : Finset (Fin n)} (hB : B ∈ H) {u : Fin n} (hu : u ∈ B) :
    2 * (H.filter fun a => u ∈ a).card + (P.filter fun a => u ∈ a).card + B.card ≤ n + 2 := by
  classical
  let Q := P.filter fun a => u ∈ a
  let U := H.filter fun a => u ∈ a
  let R := U.erase B
  have sep : Disjoint Q R := by
    apply disjoint_left.mpr
    intro a hp hh
    have small := pair a (mem_filter.mp hp).1
    have big := large a (mem_filter.mp (mem_erase.mp hh).2).1
    omega
  have data (a) (ha : a ∈ Q ∪ R) : a ∈ P ∪ H ∧ u ∈ a ∧ a ≠ B := by
    rcases mem_union.mp ha with hp | hh
    · obtain ⟨hP, hthrough⟩ := mem_filter.mp hp
      refine ⟨mem_union_left _ hP, hthrough, ?_⟩
      intro eqn
      subst a
      have small := pair B hP
      have big := large B hB
      omega
    · obtain ⟨ne, hU⟩ := mem_erase.mp hh
      exact ⟨mem_union_right _ (mem_filter.mp hU).1, (mem_filter.mp hU).2, ne⟩
  have apart : ((Q ∪ R : Finset _) : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.erase u) := by
    intro a ha b hb ne
    exact erased_disjoint (data a ha).2.1 (data b hb).2.1 (linear a (data a ha).1 b (data b hb).1 ne)
  have sub : (Q ∪ R).biUnion (fun a => a.erase u) ⊆ univ \ B := by
    intro w hw
    obtain ⟨a, ha, hw⟩ := mem_biUnion.mp hw
    have avoid := erased_disjoint (data a ha).2.1 hu
      (linear a (data a ha).1 B (mem_union_right P hB) (data a ha).2.2)
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp avoid hw
      (mem_erase.mpr ⟨(mem_erase.mp hw).1, h⟩)⟩
  have cnt := card_le_card sub
  rw [card_biUnion apart, sum_union sep, card_sdiff_of_subset (subset_univ B), card_univ,
    Fintype.card_fin] at cnt
  have qcount : (∑ a ∈ Q, (a.erase u).card) = Q.card := calc
    _ = ∑ _a ∈ Q, 1 := by
      apply sum_congr rfl
      intro a ha
      rw [card_erase_of_mem (mem_filter.mp ha).2, pair a (mem_filter.mp ha).1]
    _ = _ := by simp
  have rcount : 2 * R.card ≤ ∑ a ∈ R, (a.erase u).card := calc
    _ = ∑ _a ∈ R, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hH, hthrough⟩ := mem_filter.mp (mem_erase.mp ha).2
      rw [card_erase_of_mem hthrough]
      have big := large a hH
      omega
  have contains : B ∈ U := mem_filter.mpr ⟨hB, hu⟩
  have removed : R.card = U.card - 1 := card_erase_of_mem contains
  have ambient : B.card ≤ n := by simpa using card_le_univ B
  change 2 * U.card + Q.card + B.card ≤ n + 2
  omega

/-- Each pair through a point outside a transversal has a different other endpoint on it. -/
private theorem pair_pencil_le_blocker {n : ℕ} (P : Finset (Finset (Fin n)))
    (pair : ∀ a ∈ P, a.card = 2) (C : Finset (Fin n))
    (meets : ∀ a ∈ P, (a ∩ C).Nonempty) {u : Fin n} (outside : u ∉ C) :
    (P.filter fun a => u ∈ a).card ≤ C.card := by
  classical
  have sub : (P.filter fun a => u ∈ a) ⊆ C.image (fun v => ({u, v} : Finset (Fin n))) := by
    intro a ha
    obtain ⟨hp, hu⟩ := mem_filter.mp ha
    obtain ⟨v, _, shape⟩ := pair_with_endpoint (pair a hp) hu
    obtain ⟨w, hw⟩ := meets a hp
    obtain ⟨hpair, hC⟩ := mem_inter.mp hw
    rw [shape, mem_insert, mem_singleton] at hpair
    rcases hpair with h | h
    · exact (outside (h ▸ hC)).elim
    · exact mem_image.mpr ⟨v, h ▸ hC, shape.symm⟩
  exact (card_le_card sub).trans card_image_le

/-- At a crossing edge of two heavy transversals, the available colors dominate
the degree of each endpoint. The heavy supports may have any precoloring. -/
theorem crossing_list_ge_degrees {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (pair : ∀ a ∈ P, a.card = 2) (large : ∀ a ∈ H, 3 ≤ a.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    {B C : Finset (Fin n)} (hB : B ∈ H) (hC : C ∈ H)
    (meetsB : ∀ a ∈ P, (a ∩ B).Nonempty) (meetsC : ∀ a ∈ P, (a ∩ C).Nonempty)
    {u v : Fin n} (edge : {u,v} ∈ P) (uB : u ∈ B) (uC : u ∉ C) (vC : v ∈ C) (vB : v ∉ B) :
    max (P.filter fun a => u ∈ a).card (P.filter fun a => v ∈ a).card ≤
      (supportList H c {u,v}).card := by
  classical
  have ux := heavy_pair_incidence_at_blocker P H pair large linear hB uB
  have vx := heavy_pair_incidence_at_blocker P H pair large linear hC vC
  have du := pair_pencil_le_blocker P pair C meetsC uC
  have dv := pair_pencil_le_blocker P pair B meetsB vB
  have pu : 0 < (P.filter fun a => u ∈ a).card :=
    card_pos.mpr ⟨{u,v}, mem_filter.mpr ⟨edge, by simp⟩⟩
  have pv : 0 < (P.filter fun a => v ∈ a).card :=
    card_pos.mpr ⟨{u,v}, mem_filter.mpr ⟨edge, by simp⟩⟩
  have bu := large B hB
  have cv := large C hC
  have cu : (heavyColors H c u).card ≤ (H.filter fun a => u ∈ a).card := card_image_le
  have cw : (heavyColors H c v).card ≤ (H.filter fun a => v ∈ a).card := card_image_le
  have union := card_union_le (heavyColors H c u) (heavyColors H c v)
  have total := card_sdiff_add_card_eq_card (subset_univ (heavyColors H c u ∪ heavyColors H c v))
  simp only [card_univ, Fintype.card_fin] at total
  rw [supportList_pair, pairList]
  apply max_le <;> omega

/-- The available list covers the entire degree of a crossing edge in the line graph. -/
theorem crossing_list_ge_degree_sum_sub_two {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (pair : ∀ a ∈ P, a.card = 2) (large : ∀ a ∈ H, 3 ≤ a.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    {B C : Finset (Fin n)} (hB : B ∈ H) (hC : C ∈ H)
    (meetsB : ∀ a ∈ P, (a ∩ B).Nonempty) (meetsC : ∀ a ∈ P, (a ∩ C).Nonempty)
    {u v : Fin n} (edge : {u,v} ∈ P) (uB : u ∈ B) (uC : u ∉ C) (vC : v ∈ C) (vB : v ∉ B) :
    (P.filter fun a => u ∈ a).card + (P.filter fun a => v ∈ a).card - 2 ≤
      (supportList H c {u,v}).card := by
  classical
  have ux := heavy_pair_incidence_at_blocker P H pair large linear hB uB
  have vx := heavy_pair_incidence_at_blocker P H pair large linear hC vC
  have du := pair_pencil_le_blocker P pair C meetsC uC
  have dv := pair_pencil_le_blocker P pair B meetsB vB
  have pu : 0 < (P.filter fun a => u ∈ a).card :=
    card_pos.mpr ⟨{u,v}, mem_filter.mpr ⟨edge, by simp⟩⟩
  have pv : 0 < (P.filter fun a => v ∈ a).card :=
    card_pos.mpr ⟨{u,v}, mem_filter.mpr ⟨edge, by simp⟩⟩
  have cu : (heavyColors H c u).card ≤ (H.filter fun a => u ∈ a).card := card_image_le
  have cw : (heavyColors H c v).card ≤ (H.filter fun a => v ∈ a).card := card_image_le
  have union := card_union_le (heavyColors H c u) (heavyColors H c v)
  have total := card_sdiff_add_card_eq_card (subset_univ (heavyColors H c u ∪ heavyColors H c v))
  simp only [card_univ, Fintype.card_fin] at total
  rw [supportList_pair, pairList]
  omega


end W64.PairPalette
