import Mathlib
import PatternRestriction

namespace Erdos132.PaletteCompression

open Erdos132.PatternRestriction Erdos132.PlanarGram

/-- Removing an unused palette label preserves every measured upper edge. -/
theorem exists_compression {n k : ℕ} (positive : 0 < k)
    (c : Colouring n (k + 1)) (omitted : Fin (k + 1))
    (missing : ∀ i j, i < j → c i j ≠ omitted)
    (p : Fin n → Plane) (x : Fin (k + 1) → ℝ)
    (injective : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) = x (c i j)) :
    ∃ (d : Colouring n k) (y : Fin k → ℝ),
      Function.Injective y ∧
      (∀ i j, i < j → sqDist (p i) (p j) = y (d i j)) ∧
      (∀ i j, i < j → omitted.succAbove (d i j) = c i j) := by
  classical
  let d (i j : Fin n) : Fin k :=
    if distinct : c i j ≠ omitted then
      Classical.choose (Fin.exists_succAbove_eq distinct)
    else
      ⟨0, positive⟩
  let y (colour : Fin k) : ℝ := x (omitted.succAbove colour)
  have restored (i j : Fin n) (ordered : i < j) :
      omitted.succAbove (d i j) = c i j := by
    dsimp only [d]
    rw [dif_pos (missing i j ordered)]
    exact Classical.choose_spec (Fin.exists_succAbove_eq (missing i j ordered))
  refine ⟨d, y, injective.comp Fin.succAbove_right_injective, ?_, restored⟩
  intro i j ordered
  change sqDist (p i) (p j) = x (omitted.succAbove (d i j))
  rw [restored i j ordered]
  exact measured i j ordered

/-- The normalized off-diagonal labels provide the missing-color premise. -/
theorem exists_compression_of_missing_label {n k : ℕ} (positive : 0 < k)
    (c : Colouring n (k + 1)) (omitted : Fin (k + 1))
    (missing : ∀ i j, i ≠ j → label c i j ≠ omitted)
    (p : Fin n → Plane) (x : Fin (k + 1) → ℝ)
    (injective : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) = x (c i j)) :
    ∃ (d : Colouring n k) (y : Fin k → ℝ),
      Function.Injective y ∧
      (∀ i j, i < j → sqDist (p i) (p j) = y (d i j)) ∧
      (∀ i j, i < j → omitted.succAbove (d i j) = c i j) := by
  apply exists_compression positive c omitted ?_ p x injective measured
  intro i j ordered
  simpa only [label, min_eq_left ordered.le, max_eq_right ordered.le] using
    missing i j ordered.ne

end Erdos132.PaletteCompression

#print axioms Erdos132.PaletteCompression.exists_compression
#print axioms Erdos132.PaletteCompression.exists_compression_of_missing_label
