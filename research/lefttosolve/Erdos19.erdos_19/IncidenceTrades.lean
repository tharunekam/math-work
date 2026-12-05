import FormalConjectures.ErdosProblems.«19»

/-! A signed dependence of the block indicators in the dual EFL family.
At a point of a positive block, the other points of that block must be paid
for by distinct negative blocks avoiding the chosen point. -/

namespace EFLTrades

open Finset

variable {α : Type*} [DecidableEq α]

/-- If opposite blocks cover a line and intersect it in at most one point,
the blocks through a selected point cannot cover any of the remaining points. -/
theorem cover_multiplicity_bound (A : Finset α) (N : Finset (Finset α))
    (meet : ∀ B ∈ N, (B ∩ A).card ≤ 1)
    (cover : ∀ y ∈ A, ∃ B ∈ N, y ∈ B) {x : α} (hx : x ∈ A) :
    A.card + (N.filter (x ∈ ·)).card ≤ N.card + 1 := by
  classical
  let away := N.filter fun B => x ∉ B
  have sub : A.erase x ⊆ away.biUnion (fun B => B ∩ A) := by
    intro y hy
    obtain ⟨hyx, hya⟩ := mem_erase.mp hy
    obtain ⟨B, hB, hyB⟩ := cover y hya
    have hxB : x ∉ B := by
      intro h
      exact hyx (card_le_one.mp (meet B hB) y (mem_inter.mpr ⟨hyB, hya⟩)
        x (mem_inter.mpr ⟨h, hx⟩))
    exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, hxB⟩, mem_inter.mpr ⟨hyB, hya⟩⟩
  have bound := (card_le_card sub).trans (card_biUnion_le_card_mul away
    (fun B => B ∩ A) 1 (fun B hB => meet B (mem_filter.mp hB).1))
  rw [mul_one, card_erase_of_mem hx] at bound
  have split := N.card_filter_add_card_filter_not (fun B => x ∈ B)
  change (N.filter (x ∈ ·)).card + away.card = N.card at split
  have nonempty := card_pos.mpr ⟨x, hx⟩
  omega

/-- Balance at a point of a positive block forces a negative block at that point. -/
theorem negative_block_at (K : Finset (Finset α)) (weight : Finset α → ℝ)
    (balance : ∀ x : α, ∑ B ∈ K.filter (x ∈ ·), weight B = 0)
    {A : Finset α} (hA : A ∈ K) (hpos : 0 < weight A) {x : α} (hx : x ∈ A) :
    ∃ B ∈ K, weight B < 0 ∧ x ∈ B := by
  by_contra! hn
  have nonneg : ∀ B ∈ K.filter (x ∈ ·), 0 ≤ weight B := by
    intro B hB
    obtain ⟨hBK, hxB⟩ := mem_filter.mp hB
    exact le_of_not_gt (fun hneg => hn B hBK hneg hxB)
  have pos := sum_pos' nonneg ⟨A, mem_filter.mpr ⟨hA, hx⟩, hpos⟩
  rw [balance x] at pos
  exact (lt_irrefl 0) pos

/-- Local slack in the signed-incidence bound. For an equal-size negative
side, this forces multiplicity exactly one at every point of a positive block. -/
theorem trade_multiplicity_bound (K : Finset (Finset α)) (weight : Finset α → ℝ)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (balance : ∀ x : α, ∑ B ∈ K.filter (x ∈ ·), weight B = 0)
    {A : Finset α} (hA : A ∈ K) (hpos : 0 < weight A) {x : α} (hx : x ∈ A) :
    let N := K.filter (fun B => weight B < 0)
    A.card + (N.filter (x ∈ ·)).card ≤ N.card + 1 := by
  classical
  apply cover_multiplicity_bound _ _ _ _ hx
  · intro B hB
    obtain ⟨hBK, hneg⟩ := mem_filter.mp hB
    exact linear B hBK A hA (fun e => (not_lt_of_ge hpos.le) (e ▸ hneg))
  · intro y hy
    obtain ⟨B, hB, hn, hyB⟩ := negative_block_at K weight balance hA hpos hy
    exact ⟨B, mem_filter.mpr ⟨hB, hn⟩, hyB⟩

end EFLTrades
