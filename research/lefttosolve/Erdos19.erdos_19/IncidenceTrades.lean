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

/-- A positive block with as many points as there are negative blocks has a
unique negative block through each of its points. -/
theorem negative_unique_of_tight (K : Finset (Finset α)) (weight : Finset α → ℝ)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (balance : ∀ x : α, ∑ B ∈ K.filter (x ∈ ·), weight B = 0)
    {A : Finset α} (hA : A ∈ K) (hp : 0 < weight A)
    (tight : A.card = (K.filter fun B => weight B < 0).card)
    {x : α} (hx : x ∈ A) :
    ∃! B, (B ∈ K ∧ weight B < 0) ∧ x ∈ B := by
  classical
  let N := K.filter fun B => weight B < 0
  have bound := trade_multiplicity_bound K weight linear balance hA hp hx
  change A.card + (N.filter (x ∈ ·)).card ≤ N.card + 1 at bound
  change A.card = N.card at tight
  have one : (N.filter (x ∈ ·)).card ≤ 1 := by omega
  obtain ⟨B, hB, hn, hxB⟩ := negative_block_at K weight balance hA hp hx
  refine ⟨B, ⟨⟨hB, hn⟩, hxB⟩, ?_⟩
  rintro C ⟨⟨hC, hnC⟩, hxC⟩
  exact card_le_one.mp one C (mem_filter.mpr ⟨mem_filter.mpr ⟨hC, hnC⟩, hxC⟩)
    B (mem_filter.mpr ⟨mem_filter.mpr ⟨hB, hn⟩, hxB⟩)

/-- When every positive block is tight, two distinct negative blocks are
disjoint. This gives a monochromatic class in the dual coloring problem. -/
theorem disjoint_negative_of_tight (K : Finset (Finset α)) (weight : Finset α → ℝ)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (balance : ∀ x : α, ∑ B ∈ K.filter (x ∈ ·), weight B = 0)
    (tight : ∀ A ∈ K, 0 < weight A → A.card = (K.filter fun B => weight B < 0).card)
    {B C : Finset α} (hB : B ∈ K) (hC : C ∈ K)
    (hnB : weight B < 0) (hnC : weight C < 0) (hne : B ≠ C) :
    Disjoint B C := by
  classical
  have negBalance (x : α) : ∑ D ∈ K.filter (x ∈ ·), -weight D = 0 := by
    rw [sum_neg_distrib, balance, neg_zero]
  refine disjoint_left.mpr ?_
  intro x hxB hxC
  obtain ⟨A, hA, hnA, hxA⟩ := negative_block_at K (fun D => -weight D)
    negBalance hB (neg_pos.mpr hnB) hxB
  have hpA : 0 < weight A := neg_neg_iff_pos.mp hnA
  obtain ⟨D, _, unique⟩ := negative_unique_of_tight K weight linear balance hA hpA
    (tight A hA hpA) hxA
  exact hne ((unique B ⟨⟨hB, hnB⟩, hxB⟩).trans (unique C ⟨⟨hC, hnC⟩, hxC⟩).symm)

end EFLTrades
