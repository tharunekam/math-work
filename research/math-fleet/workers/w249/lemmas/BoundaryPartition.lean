import BoundaryPositions

namespace TableauFleet
open OMA.S_mo_270482

def verticalPositions (μ : YoungDiagram) (m : ℕ) : Finset ℕ :=
  (Finset.range m).image (rowPosition μ m)

def horizontalPositions (μ : YoungDiagram) (m n : ℕ) : Finset ℕ :=
  (Finset.range n).image (colPosition μ m)

theorem vertical_card (μ : YoungDiagram) (m : ℕ) : (verticalPositions μ m).card = m := by
  unfold verticalPositions
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi k hk heq
  have hi' := Finset.mem_range.mp hi
  have hk' := Finset.mem_range.mp hk
  rcases lt_trichotomy i k with h | h | h
  · exact ((rowPosition_anti h hk').ne heq.symm).elim
  · exact h
  · exact ((rowPosition_anti h hi').ne heq).elim

theorem horizontal_card {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    (horizontalPositions μ m n).card = n := by
  unfold horizontalPositions
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i _ k _ heq
  rcases lt_trichotomy i k with h | h | h
  · exact ((colPosition_mono hs h).ne heq).elim
  · exact h
  · exact ((colPosition_mono hs h).ne heq.symm).elim

theorem positions_disjoint {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    Disjoint (verticalPositions μ m) (horizontalPositions μ m n) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp hy
  have hi' := Finset.mem_range.mp hi
  by_cases cell : (i,j) ∈ μ
  · exact (boundary_cell_lt hs hi' cell).ne he
  · exact (boundary_missing_lt hi' cell).ne he.symm

theorem positions_cover {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    verticalPositions μ m ∪ horizontalPositions μ m n = Finset.range (m+n) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, hi,rfl⟩ := Finset.mem_image.mp h
      exact rowPosition_lt hs (Finset.mem_range.mp hi)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact colPosition_lt (Finset.mem_range.mp hj)
  · rw [Finset.card_range, Finset.card_union_of_disjoint (positions_disjoint hs),
      vertical_card, horizontal_card hs]

end TableauFleet
