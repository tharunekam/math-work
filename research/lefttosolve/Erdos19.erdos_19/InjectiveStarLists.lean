import PairPalette

namespace W64.PairPalette

open Finset

/-- Colors of the heavy supports through a point. -/
def heavyColors {n : ℕ} (H : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin n)
    (v : Fin n) : Finset (Fin n) :=
  (H.filter fun A => v ∈ A).image c

/-- Available colors of a pair after the heavy supports have been colored. -/
def pairList {n : ℕ} (H : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin n)
    (u v : Fin n) : Finset (Fin n) :=
  univ \ (heavyColors H c u ∪ heavyColors H c v)

theorem mem_heavyColors_iff {n : ℕ} {H : Finset (Finset (Fin n))}
    {c : Finset (Fin n) → Fin n} {v z : Fin n} :
    z ∈ heavyColors H c v ↔ ∃ A ∈ H, v ∈ A ∧ c A = z := by
  constructor
  · intro hz
    obtain ⟨A, ha, eq⟩ := mem_image.mp hz
    exact ⟨A, (mem_filter.mp ha).1, (mem_filter.mp ha).2, eq⟩
  · rintro ⟨A, ha, hv, eq⟩
    exact mem_image.mpr ⟨A, mem_filter.mpr ⟨ha, hv⟩, eq⟩

/-- With an injective heavy coloring, two distinct points have at most one
common forbidden color. The corresponding heavy support contains both points. -/
theorem heavyColors_common_le_one {n : ℕ} (H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n)))) {v w : Fin n} (hvw : v ≠ w) :
    (heavyColors H c v ∩ heavyColors H c w).card ≤ 1 := by
  have witness (z : Fin n) (hz : z ∈ heavyColors H c v ∩ heavyColors H c w) :
      ∃ A ∈ H, v ∈ A ∧ w ∈ A ∧ c A = z := by
    obtain ⟨A, hA, hvA, ca⟩ := mem_heavyColors_iff.mp (mem_inter.mp hz).1
    obtain ⟨B, hB, hwB, cb⟩ := mem_heavyColors_iff.mp (mem_inter.mp hz).2
    have eq : A = B := inj hA hB (ca.trans cb.symm)
    exact ⟨A, hA, hvA, by simpa only [eq] using hwB, ca⟩
  apply card_le_one.mpr
  intro z hz s hs
  obtain ⟨A, hA, hvA, hwA, ca⟩ := witness z hz
  obtain ⟨B, hB, hvB, hwB, cb⟩ := witness s hs
  have eq : A = B := by
    by_contra ne
    exact hvw (card_le_one.mp (linear A hA B hB ne) v (mem_inter.mpr ⟨hvA, hvB⟩)
      w (mem_inter.mpr ⟨hwA, hwB⟩))
  exact ca.symm.trans ((congrArg c eq).trans cb)

/-- The two lists of distinct spokes together contain at least the entire
pair degree at their common endpoint. -/
theorem le_card_union_pairList {n d : ℕ} (H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n)))) {u v w : Fin n} (hvw : v ≠ w)
    (budget : 2 * (H.filter fun A => u ∈ A).card + d + 1 ≤ n) :
    d ≤ (pairList H c u v ∪ pairList H c u w).card := by
  classical
  have lists : pairList H c u v ∪ pairList H c u w =
      univ \ (heavyColors H c u ∪ (heavyColors H c v ∩ heavyColors H c w)) := by
    ext z
    simp only [pairList, mem_union, mem_sdiff, mem_univ, true_and, mem_inter]
    tauto
  have common := heavyColors_common_le_one H c linear inj hvw
  have center : (heavyColors H c u).card ≤ (H.filter fun A => u ∈ A).card := card_image_le
  have count := card_union_le (heavyColors H c u) (heavyColors H c v ∩ heavyColors H c w)
  have total := card_sdiff_add_card_eq_card
    (subset_univ (heavyColors H c u ∪ (heavyColors H c v ∩ heavyColors H c w)))
  simp only [card_univ, Fintype.card_fin] at total
  rw [lists]
  omega

end W64.PairPalette
