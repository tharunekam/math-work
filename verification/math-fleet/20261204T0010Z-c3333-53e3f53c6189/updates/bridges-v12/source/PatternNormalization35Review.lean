import PatternFlags35Review
import PatternBounds35Review
import PatternTranspose35Review
import PatternDistinct35Review

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294

namespace Packing35.PatternNormalizationReview
def nwHoles (F : Family) : Tile :=
  PhysicalSymmetryReview.corner false false ∩ holes 35 F

def C3333 (F : Family) : Prop := PhysicalSymmetryReview.budgets F = (3,3,3,3)

theorem nwHoles_transpose (F : Family) :
    nwHoles (PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F) =
      PhysicalSymmetryReview.mapTile PhysicalSymmetryReview.transposeCell (nwHoles F) := by
  unfold nwHoles
  rw [PhysicalSymmetryReview.holes_mapFamily PhysicalSymmetryReview.transposeCell
        PhysicalSymmetryReview.transposeCell_involutive
        PhysicalSymmetryReview.transpose_mem_board,
      PhysicalSymmetryReview.mapTile_inter PhysicalSymmetryReview.transposeCell
        PhysicalSymmetryReview.transposeCell_involutive,
      PhysicalSymmetryReview.transpose_corner]

theorem transpose_c3333 (F : Family) (counts : C3333 F) :
    C3333 (PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F) := by
  unfold C3333 at *
  rw [PhysicalSymmetryReview.transpose_budgets, counts]

def normalizeFamily (i : PatternIndex) (F : Family) : Family :=
  if i ∈ representatives then F
  else PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F

theorem normalizeFamily_choice (i : PatternIndex) (F : Family) :
    normalizeFamily i F = F ∨
      normalizeFamily i F =
        PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F := by
  by_cases selected : i ∈ representatives
  · exact Or.inl (by simp only [normalizeFamily, if_pos selected])
  · exact Or.inr (by simp only [normalizeFamily, if_neg selected])

theorem normalizeFamily_preserves (i : PatternIndex) (F : Family)
    (packing : IsPacking 35 F) :
    IsPacking 35 (normalizeFamily i F) ∧ (normalizeFamily i F).card = F.card ∧
      (holes 35 (normalizeFamily i F)).card = (holes 35 F).card := by
  by_cases selected : i ∈ representatives
  · have unchanged : normalizeFamily i F = F := by
      simp only [normalizeFamily, if_pos selected]
    rw [unchanged]
    exact ⟨packing, rfl, rfl⟩
  · simp only [normalizeFamily, if_neg selected]
    exact PhysicalSymmetryReview.transpose_preserves packing

theorem normalizeFamily_c3333 (i : PatternIndex) (F : Family) (counts : C3333 F) :
    C3333 (normalizeFamily i F) := by
  by_cases selected : i ∈ representatives
  · simpa only [normalizeFamily, if_pos selected] using counts
  · simpa only [normalizeFamily, if_neg selected] using transpose_c3333 F counts

theorem normalizeFamily_pattern (i : PatternIndex) (F : Family)
    (catalog_member : nwHoles F = pattern i) :
    nwHoles (normalizeFamily i F) = pattern (normalizeIndex i) := by
  by_cases selected : i ∈ representatives
  · simpa only [normalizeFamily, normalizeIndex, if_pos selected] using catalog_member
  · simp only [normalizeFamily, normalizeIndex, if_neg selected]
    rw [nwHoles_transpose, catalog_member, pattern_transpose]

/-- Conditional physical normalization. The actual catalog-membership premise
is retained until its separate certificate/semantics bridge is checked. -/
theorem physical_pattern_normalization (F : Family) (packing : IsPacking 35 F)
    (counts : C3333 F) (catalog_member : ∃ i : PatternIndex, nwHoles F = pattern i) :
    ∃ (G : Family) (i : PatternIndex),
      (G = F ∨ G = PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F) ∧
      IsPacking 35 G ∧ G.card = F.card ∧
      (holes 35 G).card = (holes 35 F).card ∧ C3333 G ∧
      i ∈ representatives ∧ nwHoles G = pattern i := by
  obtain ⟨j, catalog_j⟩ := catalog_member
  obtain ⟨normalized_packing, same_tiles, same_holes⟩ :=
    normalizeFamily_preserves j F packing
  exact ⟨normalizeFamily j F, normalizeIndex j, normalizeFamily_choice j F,
    normalized_packing, same_tiles, same_holes, normalizeFamily_c3333 j F counts,
    normalizeIndex_mem j, normalizeFamily_pattern j F catalog_j⟩

/-- Physical meaning of a positive NW pattern flag, without auxiliary variables. -/
def patternFlagValue (F : Family) (flagId : ℕ) : Prop :=
  ∃ i : PatternIndex, flag i = flagId ∧ nwHoles F = pattern i

/-- The saved 329 positive literals have a true member for an oriented physical
witness. This does not assert a syntactic automorphism or full CNF extension. -/
theorem physical_normalization_clause (F : Family) (packing : IsPacking 35 F)
    (counts : C3333 F) (catalog_member : ∃ i : PatternIndex, nwHoles F = pattern i) :
    ∃ G : Family,
      (G = F ∨ G = PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F) ∧
      IsPacking 35 G ∧ G.card = F.card ∧
      (holes 35 G).card = (holes 35 F).card ∧ C3333 G ∧
      ∃ flagId ∈ representativeFlags, patternFlagValue G flagId := by
  obtain ⟨G, i, choice, legal, tiles, holes_count, budgets, selected, meaning⟩ :=
    physical_pattern_normalization F packing counts catalog_member
  exact ⟨G, choice, legal, tiles, holes_count, budgets,
    flag i, representativeFlag_mem i selected, i, rfl, meaning⟩

#print axioms nwHoles_transpose
#print axioms transpose_c3333
#print axioms normalizeFamily_choice
#print axioms normalizeFamily_preserves
#print axioms normalizeFamily_c3333
#print axioms normalizeFamily_pattern
#print axioms physical_pattern_normalization
#print axioms physical_normalization_clause

end Packing35.PatternNormalizationReview
