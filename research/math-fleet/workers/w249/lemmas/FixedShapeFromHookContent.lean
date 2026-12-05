import StandardCorrespondence
import FixedShapeMain

namespace TableauFleet

open OMA.S_mo_270482

theorem standardSlides_of_bounded
    (boundedSlides : ∀ (shape : YoungDiagram) (k : ℕ),
      (∀ c ∈ shape.cells, c.1 < k) → Nonempty (HCTraceEquiv shape k))
    (shape : YoungDiagram) :
    Nonempty ((StandardTableau shape.cells × HookTabloid shape.cells) ≃ Labeling shape.cells) := by
  let s := shape.cells
  let F := hcFuel s * s.card
  let B := (s.card + 2) * s.card
  let top := s.sup Prod.fst
  let M := 2 * (F + B) + top + 2
  have pos : 0 < M := by dsimp [M]; omega
  have rows (i : Cell) (hi : i ∈ s) : i.1 < M := by
    have h : i.1 ≤ top := Finset.le_sup (f := Prod.fst) hi
    dsimp [M]
    omega
  have bound : M ≤ M * (shape.card + 1) := by
    calc M = M * 1 := by simp
         _ ≤ M * (shape.card + 1) := Nat.mul_le_mul_left M (by omega)
  have liftRows (i : Cell) (hi : i ∈ shape.cells) := (rows i hi).trans_le bound
  obtain ⟨e⟩ := boundedSlides shape (M * (shape.card + 1)) liftRows
  have gap : 2 * (forwardCost shape.cells + backwardCost shape.cells) + 1 < (M : ℤ) := by
    change 2 * (forwardCost s + backwardCost s) + 1 < ((2 * (F+B) + top + 2 : ℕ) : ℤ)
    dsimp only [F, B, forwardCost, backwardCost]
    push_cast
    omega
  exact ⟨standardSlidesAt shape M pos rows gap e⟩

/-- A single constructive signed hook-content correspondence with the
published two algorithm traces implies the registered fixed-shape bijection. -/
theorem fixedShape_of_bounded_traces
    (boundedSlides : ∀ (shape : YoungDiagram) (k : ℕ),
      (∀ c ∈ shape.cells, c.1 < k) → Nonempty (HCTraceEquiv shape k)) :
    type_of% @OMA.S_mo_270482.main :=
  fixedShape_of_slides boundedSlides (standardSlides_of_bounded boundedSlides)

end TableauFleet
