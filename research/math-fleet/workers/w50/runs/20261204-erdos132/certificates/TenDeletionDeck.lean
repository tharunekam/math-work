module
public import TenDeletionSoundness
public import CoverageCore
public import NineLookup
public import Init.Data.List.Erase
public section

namespace Erdos132.TenDeletionBudget

open Erdos132.Coverage

/-- Each edge with old endpoints occurs once, in increasing order. -/
@[expose] def internalEdges (m : Colour) (i : Vertex) (c : Colour) : Nat :=
  (vertices.flatMap (fun a => vertices.filterMap (fun b =>
    if a < b ∧ a ≠ i ∧ b ≠ i then some (packed 9 (NineLookup.modelCode m) a b) else none))).count c

@[expose] def actualDeck (m : Colour) (f : Vertex → Colour) (i : Vertex) : Vector :=
  fun c => internalEdges m i c + hist (vertices.erase i) f c

set_option maxHeartbeats 0
set_option maxRecDepth 4096

private theorem internal_data : ∀ (m : Colour) (i : Vertex) (c : Colour),
    degree m i c ≤ counts m c ∧ internalEdges m i c = counts m c - degree m i c := by decide

private theorem erase_colour (f : Vertex → Colour) (i : Vertex) (c : Colour) :
    hist (vertices.erase i) f c = hist vertices f c - (if f i = c then 1 else 0) := by
  unfold hist
  rw [← List.erase_filter, List.length_erase]
  by_cases h : f i = c <;> simp [vertices, h]

/-- The subtraction formula computes the ordinary unordered edge counts in
each actual deletion of an original site. -/
theorem actualDeck_eq (m : Colour) (f : Vertex → Colour) (i : Vertex) :
    actualDeck m f i = afterDelete m (hist vertices f) i (f i) := by
  funext c
  obtain ⟨le, old⟩ := internal_data m i c
  have bound : (if f i = c then 1 else 0) ≤ hist vertices f c := by
    by_cases h : f i = c
    · rw [if_pos h]
      apply List.length_pos_of_mem (a := i)
      exact List.mem_filter.mpr ⟨by simp [vertices], by simp [h]⟩
    · simp [h]
  change internalEdges m i c + hist (vertices.erase i) f c = _
  rw [old, erase_colour]
  unfold afterDelete
  omega

/-- In every ten-vertex one-point extension of a retained model, some
nine-vertex deletion has a colour-frequency statistic that none of the
four retained models can have. -/
theorem some_bad_deletion (m : Colour) (f : Vertex → Colour) :
    ∃ i : Vertex, allowed (squareTotal (actualDeck m f i)) = false := by
  classical
  apply Classical.byContradiction
  intro h
  apply no_extension m f
  intro i
  have good : allowed (squareTotal (actualDeck m f i)) = true := by
    cases e : allowed (squareTotal (actualDeck m f i)) with
    | false => exact (h ⟨i, e⟩).elim
    | true => rfl
  simpa only [actualDeck_eq] using good

end Erdos132.TenDeletionBudget

#print axioms Erdos132.TenDeletionBudget.actualDeck_eq
#print axioms Erdos132.TenDeletionBudget.some_bad_deletion
