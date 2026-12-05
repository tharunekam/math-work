import ForestLists
import StarIncidences

namespace W64.PairPalette

open Finset

/-- Extend an injective heavy-support coloring over a pair forest. The
specified endpoints orient the pairs away from the roots. -/
theorem color_oriented_pair_forest {n : ℕ} (P H : Finset (Finset (Fin n)))
    (tail head : Finset (Fin n) → Fin n) (level : Fin n → ℕ)
    (shape : ∀ a ∈ P, a = {tail a, head a})
    (growth : ∀ a ∈ P, level (tail a) < level (head a))
    (childUnique : Set.InjOn head (P : Set (Finset (Fin n))))
    (large : ∀ a ∈ H, 3 ≤ a.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n)))) :
    ∃ color : Finset (Fin n) → Fin n, (∀ a ∈ H, color a = c a) ∧
      ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).Nonempty → color a ≠ color b := by
  classical
  have ends (a) (ha : a ∈ P) : tail a ≠ head a := by
    intro same
    have rise := growth a ha
    rw [same] at rise
    exact (Nat.lt_irrefl _) rise
  have pair (a) (ha : a ∈ P) : a.card = 2 :=
    (congrArg Finset.card (shape a ha)).trans (card_pair (ends a ha))
  have member (a) (ha : a ∈ P) (x : Fin n) : x ∈ a ↔ x = tail a ∨ x = head a := by
    have eq := congrArg (fun b : Finset (Fin n) => x ∈ b) (shape a ha)
    change (x ∈ a) = (x ∈ ({tail a, head a} : Finset (Fin n))) at eq
    rw [eq, mem_insert, mem_singleton]
  let deg (u : Fin n) := (P.filter fun a => u ∈ a).card
  have paletteBudget (u : Fin n) : 2 * (heavyColors H c u).card + deg u + 1 ≤ n := by
    have count : (heavyColors H c u).card ≤ (H.filter fun a => u ∈ a).card := card_image_le
    have bound := heavy_pair_incidence P H pair large linear u
    dsimp only [deg]
    omega
  have pos (a) (ha : a ∈ P) (x) (hx : x ∈ a) : 0 < deg x :=
    card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hx⟩⟩
  let L := fun a => pairList H c (tail a) (head a)
  have size (a) (ha : a ∈ P) : 2 ≤ (L a).card := by
    have left := pos a ha (tail a) ((member a ha _).2 (Or.inl rfl))
    have right := pos a ha (head a) ((member a ha _).2 (Or.inr rfl))
    have bound := residual_list (heavyColors H c (tail a)) (heavyColors H c (head a))
      (paletteBudget (tail a)) (paletteBudget (head a))
    change deg (tail a) + deg (head a) + 2 ≤ 2 * (L a).card at bound
    omega
  have pairUnion (a) (ha : a ∈ P) (b) (hb : b ∈ P) (ne : a ≠ b) (hub : tail a = tail b) :
      (P.filter (fun e => tail e = tail a ∨ head e = tail a)).card ≤ (L a ∪ L b).card := by
    have linH (A) (hA : A ∈ H) (B) (hB : B ∈ H) (hne : A ≠ B) :=
      linear A (mem_union_right P hA) B (mem_union_right P hB) hne
    have leaves : head a ≠ head b := fun h => ne (childUnique ha hb h)
    have bound := le_card_union_pairList H c linH inj leaves (heavy_pair_incidence P H pair large linear (tail a))
    rw [oriented_pair_filter P tail head shape (tail a)]
    simpa only [L, ← hub] using bound
  obtain ⟨g, free, proper⟩ :=
    forest_list_coloring P tail head level growth childUnique (c ∅) L size pairUnion
  have cross (a) (ha : a ∈ P) (B) (hB : B ∈ H) (hit : (a ∩ B).Nonempty) : g a ≠ c B := by
    obtain ⟨x, hx⟩ := hit
    have blocked : c B ∈ heavyColors H c x :=
      mem_heavyColors_iff.mpr ⟨B, hB, (mem_inter.mp hx).2, rfl⟩
    have good : g a ∉ heavyColors H c (tail a) ∪ heavyColors H c (head a) :=
      (mem_sdiff.mp (free a ha)).2
    intro same
    apply good
    rw [same]
    rcases (member a ha x).1 (mem_inter.mp hx).1 with h | h
    · exact mem_union_left _ (h ▸ blocked)
    · exact mem_union_right _ (h ▸ blocked)
  have groupProper (a) (ha : a ∈ P) (b) (hb : b ∈ P) (ne : a ≠ b)
      (hit : (a ∩ b).Nonempty) : g a ≠ g b := by
    obtain ⟨x, hx⟩ := hit
    apply proper a ha b hb ne
    rcases (member a ha x).1 (mem_inter.mp hx).1 with h | h <;>
      rcases (member b hb x).1 (mem_inter.mp hx).2 with k | k
    · exact Or.inl (h.symm.trans k)
    · exact Or.inr (Or.inl (h.symm.trans k))
    · exact Or.inr (Or.inr (Or.inl (h.symm.trans k)))
    · exact Or.inr (Or.inr (Or.inr (h.symm.trans k)))
  let color (a : Finset (Fin n)) := if a ∈ H then c a else g a
  refine ⟨color, fun a ha => if_pos ha, ?_⟩
  intro a ha b hb ne hit
  by_cases hA : a ∈ H
  · by_cases hB : b ∈ H
    · simpa only [color, if_pos hA, if_pos hB] using (fun eqn => ne (inj hA hB eqn) : c a ≠ c b)
    · have bp := (mem_union.mp hb).resolve_right hB
      have rev : (b ∩ a).Nonempty := by rwa [inter_comm]
      simpa only [color, if_pos hA, if_neg hB] using (cross b bp a hA rev).symm
  · have ap := (mem_union.mp ha).resolve_right hA
    by_cases hB : b ∈ H
    · simpa only [color, if_neg hA, if_pos hB] using cross a ap b hB hit
    · have bp := (mem_union.mp hb).resolve_right hB
      simpa only [color, if_neg hA, if_neg hB] using groupProper a ap b bp ne hit

end W64.PairPalette
