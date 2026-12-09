import PatternRestriction

namespace Erdos132.IndexedPalette

open Finset Erdos132.PlanarGram Erdos132.PatternRestriction
open scoped Classical

/-- A physical palette of at least k distances uses every label of any
k-color encoding, even if the encoding initially allows unused labels. -/
theorem every_color {n k : Nat} (p : Fin n → Plane) (x : Fin k → ℝ)
    (color : Colouring n k)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) = x (color i j))
    (sites : Finset (Fin n))
    (large : k ≤ ((sites.image p).offDiag.image (fun pair => dist pair.1 pair.2)).card) :
    ∀ r : Fin k, ∃ i j : Fin n,
      i ∈ sites ∧ j ∈ sites ∧ i < j ∧ color i j = r := by
  intro r
  by_contra absent
  have avoid (i j : Fin n) (hi : i ∈ sites) (hj : j ∈ sites) (ordered : i < j) :
      color i j ≠ r := by
    intro same
    exact absent ⟨i, j, hi, hj, ordered, same⟩
  let remaining : Finset (Fin k) := Finset.univ.erase r
  let lengths : Finset ℝ := remaining.image (fun c => Real.sqrt (x c))
  have observed (i j : Fin n) (hi : i ∈ sites) (hj : j ∈ sites) (ordered : i < j) :
      dist (p i) (p j) ∈ lengths := by
    apply Finset.mem_image.mpr
    refine ⟨color i j, Finset.mem_erase.mpr ⟨avoid i j hi hj ordered, Finset.mem_univ _⟩, ?_⟩
    rw [← measured i j ordered]
    simp only [sqDist, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg]
  have included :
      (sites.image p).offDiag.image (fun pair => dist pair.1 pair.2) ⊆ lengths := by
    intro length present
    obtain ⟨⟨a, b⟩, pair, rfl⟩ := Finset.mem_image.mp present
    obtain ⟨ha, hb, different⟩ := Finset.mem_offDiag.mp pair
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have distinct : i ≠ j := fun equal => different (congrArg p equal)
    rcases lt_or_gt_of_ne distinct with ordered | ordered
    · exact observed i j hi hj ordered
    · simpa only [dist_comm (p j) (p i)] using observed j i hj hi ordered
  have bounded : ((sites.image p).offDiag.image (fun pair => dist pair.1 pair.2)).card
      ≤ remaining.card := (Finset.card_le_card included).trans Finset.card_image_le
  have count : remaining.card = k - 1 := by
    simp only [remaining, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin]
  rw [count] at bounded
  have positive := r.isLt
  omega

/-- A lower bound after every deletion gives every color a surviving edge. -/
theorem after_deletion {n k : Nat} (p : Fin n → Plane) (x : Fin k → ℝ)
    (color : Colouring n k)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) = x (color i j))
    (large : ∀ omitted : Fin n,
      k ≤ (((Finset.univ.erase omitted).image p).offDiag.image
        (fun pair => dist pair.1 pair.2)).card) :
    ∀ omitted : Fin n, ∀ r : Fin k, ∃ i j : Fin n,
      i < j ∧ i ≠ omitted ∧ j ≠ omitted ∧ color i j = r := by
  intro omitted r
  obtain ⟨i, j, hi, hj, ordered, same⟩ :=
    every_color p x color measured (Finset.univ.erase omitted) (large omitted) r
  exact ⟨i, j, ordered, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp hj).1, same⟩

end Erdos132.IndexedPalette

#print axioms Erdos132.IndexedPalette.every_color
#print axioms Erdos132.IndexedPalette.after_deletion
