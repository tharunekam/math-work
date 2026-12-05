import BoundaryPositions
import Mathlib.Data.Finset.Prod

namespace TableauFleet

open OMA.S_mo_270482

private theorem memExplicitProduct {α β : Type*} {s : Finset α} {t : Finset β} {a : α} {b : β} :
    (a,b) ∈ s.product t ↔ a ∈ s ∧ b ∈ t := Finset.mem_product

theorem explicitProductCard {α β : Type*} (s : Finset α) (t : Finset β) :
    (s.product t).card = s.card*t.card := Finset.card_product _ _

theorem rightArmCells (μ : YoungDiagram) (i j : ℕ) :
    (μ.cells.filter fun u => u.1 = i ∧ j < u.2) =
      ({i} : Finset ℕ).product (Finset.Ico (j+1) (μ.rowLen i)) := by
  ext ⟨a,b⟩
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, memExplicitProduct,
    Finset.mem_singleton, Finset.mem_Ico, YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨h, rfl, hj⟩
    exact ⟨rfl, by omega, h⟩
  · rintro ⟨rfl, hj, h⟩
    exact ⟨h, rfl, by omega⟩

theorem belowLegCells (μ : YoungDiagram) (i j : ℕ) :
    (μ.cells.filter fun u => u.2 = j ∧ i < u.1) =
      (Finset.Ico (i+1) (μ.colLen j)).product ({j} : Finset ℕ) := by
  ext ⟨a,b⟩
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, memExplicitProduct,
    Finset.mem_singleton, Finset.mem_Ico, YoungDiagram.mem_iff_lt_colLen]
  constructor
  · rintro ⟨h, rfl, hi⟩
    exact ⟨⟨by omega, h⟩, rfl⟩
  · rintro ⟨⟨hi,h⟩, rfl⟩
    exact ⟨h, rfl, by omega⟩

theorem hookLength_position {μ : YoungDiagram} {m n i j : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hi : i < m) (hc : (i,j) ∈ μ) :
    hookLength μ.cells (i,j) = rowPosition μ m i - colPosition μ m j := by
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have ht := YoungDiagram.mem_iff_lt_colLen.mp hc
  have hb := (bounds_of_rectangle hs).2 j
  simp only [hookLength, rightArmCells, belowLegCells, explicitProductCard, Finset.card_singleton,
    one_mul, mul_one, Nat.card_Ico, rowPosition, colPosition]
  omega

end TableauFleet
