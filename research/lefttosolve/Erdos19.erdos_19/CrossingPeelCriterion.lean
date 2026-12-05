import PairConflicts
import SaturatedRectangle

namespace W64.PairPalette

open Finset

/-- A crossing pair has at least as many available colors as conflicting pairs. -/
theorem crossing_conflict_card_le_list {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (pair : ∀ a ∈ P, a.card = 2) (large : ∀ a ∈ H, 3 ≤ a.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    {B C : Finset (Fin n)} (hB : B ∈ H) (hC : C ∈ H)
    (cross : ∀ e ∈ P, crossing B C e) {e : Finset (Fin n)} (he : e ∈ P) :
    (P.filter fun a => e ≠ a ∧ (e ∩ a).Nonempty).card ≤ (supportList H c e).card := by
  classical
  have hits (f) (hf : f ∈ P) : (f ∩ B).Nonempty ∧ (f ∩ C).Nonempty := by
    obtain ⟨u, hu, v, hv, rfl⟩ := cross f hf
    exact ⟨⟨u, mem_inter.mpr ⟨by simp, (mem_sdiff.mp hu).1⟩⟩,
      v, mem_inter.mpr ⟨by simp, (mem_sdiff.mp hv).1⟩⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := cross e he
  exact (pair_conflict_card_le P u v he).trans
    (crossing_list_ge_degree_sum_sub_two P H c pair large linear hB hC
      (fun f hf => (hits f hf).1) (fun f hf => (hits f hf).2) he
      (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2)

/-- A nonempty crossing family admits greedy deletion unless it fills the whole rectangle. -/
theorem crossing_peel_or_rectangle {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (pair : ∀ a ∈ P, a.card = 2) (large : ∀ a ∈ H, 3 ≤ a.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    {B C : Finset (Fin n)} (hB : B ∈ H) (hC : C ∈ H)
    (cross : ∀ e ∈ P, crossing B C e) (occupied : P.Nonempty) :
    (∃ e ∈ P, (P.filter fun a => e ≠ a ∧ (e ∩ a).Nonempty).card < (supportList H c e).card) ∨
      (Disjoint B C ∧ ∀ u ∈ B, ∀ v ∈ C, ({u,v} : Finset (Fin n)) ∈ P) := by
  classical
  apply or_iff_not_imp_left.mpr
  intro noPeel
  apply saturated_cross_rectangle P H c occupied pair large linear hB hC cross
  intro u _ v _ he
  have tight : (supportList H c {u,v}).card ≤
      (P.filter fun a => ({u,v} : Finset (Fin n)) ≠ a ∧ (({u,v} : Finset (Fin n)) ∩ a).Nonempty).card :=
    le_of_not_gt fun h => noPeel ⟨_, he, h⟩
  exact tight.trans (pair_conflict_card_le P u v he)

/-- Every nonempty proper subfamily of the crossing family admits greedy deletion. -/
theorem proper_crossing_peel {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (pair : ∀ a ∈ P, a.card = 2) (large : ∀ a ∈ H, 3 ≤ a.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    {B C : Finset (Fin n)} (hB : B ∈ H) (hC : C ∈ H)
    (cross : ∀ e ∈ P, crossing B C e) (S : Finset (Finset (Fin n))) (sub : S ⊆ P)
    (proper : S ≠ P) (occupied : S.Nonempty) :
    ∃ e ∈ S, (S.filter fun a => e ≠ a ∧ (e ∩ a).Nonempty).card < (supportList H c e).card := by
  classical
  have inc : S ∪ H ⊆ P ∪ H := union_subset_union_left sub
  rcases crossing_peel_or_rectangle S H c (fun a ha => pair a (sub ha)) large
    (fun a ha b hb => linear a (inc ha) b (inc hb)) hB hC
    (fun e he => cross e (sub he)) occupied with peel | ⟨_, full⟩
  · exact peel
  · apply (proper (Subset.antisymm sub ?_)).elim
    intro e he
    obtain ⟨u, hu, v, hv, rfl⟩ := cross e he
    exact full u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1

end W64.PairPalette
