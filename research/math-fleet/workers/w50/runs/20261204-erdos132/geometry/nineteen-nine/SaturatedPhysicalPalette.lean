import PatternRestriction

namespace Erdos132.SaturatedPhysicalPalette

open Finset Erdos132.PlanarGram
open scoped Classical

/-- If k distinct squared lengths are already realized in a board with at
most k distances, they contain the squared length of every distinct pair. -/
theorem sqDist_mem {k : Nat} (board : Finset Plane) (x : Fin k → ℝ)
    (injective : Function.Injective x)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ k)
    (realized : ∀ color : Fin k, ∃ a ∈ board, ∃ b ∈ board,
      a ≠ b ∧ sqDist a b = x color)
    (a b : Plane) (ha : a ∈ board) (hb : b ∈ board) (different : a ≠ b) :
    ∃ color : Fin k, sqDist a b = x color := by
  let distances := board.offDiag.image (fun pair => dist pair.1 pair.2)
  let squares := distances.image (fun d : ℝ => d^2)
  let values := Finset.univ.image x
  have observed (u v : Plane) (hu : u ∈ board) (hv : v ∈ board) (ne : u ≠ v) :
      sqDist u v ∈ squares := by
    apply Finset.mem_image.mpr
    refine ⟨dist u v, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, ne⟩, rfl⟩
  have included : values ⊆ squares := by
    intro value present
    obtain ⟨color, _, rfl⟩ := Finset.mem_image.mp present
    obtain ⟨u, hu, v, hv, ne, equal⟩ := realized color
    rw [← equal]
    exact observed u v hu hv ne
  have count : values.card = k := by
    rw [Finset.card_image_of_injective _ injective]
    simp
  have small : squares.card ≤ k := Finset.card_image_le.trans few
  have equal : values = squares :=
    Finset.eq_of_subset_of_card_le included (by simpa only [count] using small)
  have present := observed a b ha hb different
  rw [← equal] at present
  obtain ⟨color, _, measured⟩ := Finset.mem_image.mp present
  exact ⟨color, measured.symm⟩

end Erdos132.SaturatedPhysicalPalette

#print axioms Erdos132.SaturatedPhysicalPalette.sqDist_mem
