import BoundaryCounts
import ContentMultiplicity
import ComplementMultiplicity

namespace TableauFleet
open OMA.S_mo_270482

private theorem positive_distance_balance {μ : YoungDiagram} {m n d : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (hd : 0 < d) :
    (contentMultiset m μ.cells).count d + (contentMultiset n μ.transpose.cells).count d +
      (hookMultiset (rotComplement m n μ.cells)).count d + emptyRowEnds m d + emptyRowEnds n d =
      (m+n-d) + (hookMultiset μ.cells).count d := by
  have h₁ := (content_and_baseline (d := d) hs).trans (count_vertical_ends hs)
  have h₂ := (content_and_baseline (d := d) (transpose_subset hs)).trans (count_horizontal_ends hs)
  have h₃ := count_complement_hooks hs hd
  have h₄ := count_shape_hooks hs hd
  have h := boundaryDistanceCount (m+n) d (verticalPositions μ m)
  omega

private def noCells : YoungDiagram where
  cells := ∅
  isLowerSet := by
    intro a b h hc
    exact (Finset.notMem_empty _ hc).elim

private theorem noCells_transpose : noCells.transpose.cells = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have h := YoungDiagram.mem_transpose.mp hc
  exact Finset.notMem_empty _ h

private theorem rotComplement_empty (m n : ℕ) :
    rotComplement m n ∅ = rectangle m n := by
  ext c
  rw [rotComplement_mem_iff]
  simp

private theorem hook_count_zero (s : Finset Cell) : (hookMultiset s).count 0 = 0 := by
  rw [hookMultiset,countMappedCells]
  have h : s.filter (fun c => hookLength s c = 0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    exact (hookLength_pos s c).ne' (Finset.mem_filter.mp hc).2
  simp [h]

private theorem content_count_zero {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    (contentMultiset m μ.cells).count 0 = 0 := by
  rw [content_count_rows hs]
  simp

/-- For a Young diagram inside a rectangle, match the hook lengths of the
diagram and the rectangle to the two content multisets and the hook lengths
of the rotated complement. The equality preserves all multiplicities. -/
theorem rectangleHookIdentity {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    hookMultiset μ.cells + hookMultiset (rectangle m n) =
      (contentMultiset m μ.cells + contentMultiset n μ.transpose.cells) +
        hookMultiset (rotComplement m n μ.cells) := by
  apply Multiset.ext
  intro d
  simp only [Multiset.count_add]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [hook_count_zero, hook_count_zero, content_count_zero hs,
      content_count_zero (transpose_subset hs), hook_count_zero]
  · have h₁ := positive_distance_balance hs hd
    have hs₀ : noCells.cells ⊆ rectangle m n := Finset.empty_subset _
    have h₂ := positive_distance_balance hs₀ hd
    have h₀ : noCells.cells = ∅ := rfl
    have hrect : (hookMultiset (rectangle m n)).count d + emptyRowEnds m d + emptyRowEnds n d =
        m+n-d := by
      simpa [h₀, noCells_transpose, rotComplement_empty, contentMultiset, hookMultiset] using h₂
    omega

end TableauFleet
