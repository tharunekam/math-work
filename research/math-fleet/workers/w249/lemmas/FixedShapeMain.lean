import HookContentTrace
import FixedShapeFactors
import FiniteTableaux
import SplitLabeling
import TransposeHooks
import RectangleHookArrays
import RotateOrder
import CancelTag

namespace TableauFleet

open OMA.S_mo_270482

def rectangleYoung (m n : ℕ) : YoungDiagram where
  cells := rectangle m n
  isLowerSet := by
    intro a b hba ha
    obtain ⟨hi, hj⟩ := (rect_mem_iff m n a).1 ha
    exact (rect_mem_iff m n b).2 ⟨hba.1.trans_lt hi, hba.2.trans_lt hj⟩

/-- Compose the signed and ordinary slide correspondences into the literal
fixed-partition bijection. The cancellation matching only uses pairs actually
related by the tagged map. -/
theorem fixedShape_of_slides
    (boundedSlides : ∀ (shape : YoungDiagram) (k : ℕ),
      (∀ c ∈ shape.cells, c.1 < k) → Nonempty (HCTraceEquiv shape k))
    (standardSlides : ∀ shape : YoungDiagram,
      Nonempty ((StandardTableau shape.cells × HookTabloid shape.cells) ≃ Labeling shape.cells)) :
    type_of% @OMA.S_mo_270482.main := by
  intro m n _ _ shape hs
  let s := shape.cells
  let t := shape.transpose.cells
  let R := rectangle m n
  let μ := rotComplement m n s
  have rows : ∀ c ∈ shape.cells, c.1 < m := fun c hc => ((rect_mem_iff m n c).1 (hs hc)).1
  have cols : ∀ c ∈ shape.transpose.cells, c.1 < n := by
    intro c hc
    have ht : c ∈ shape.transpose := hc
    have hcell : c.swap ∈ shape.cells := YoungDiagram.mem_transpose.mp ht
    exact ((rect_mem_iff m n c.swap).1 (hs hcell)).2
  obtain ⟨hc₁⟩ := boundedSlides shape m rows
  obtain ⟨hc₂⟩ := boundedSlides shape.transpose n cols
  obtain ⟨regular⟩ := standardSlides shape
  obtain ⟨rectangleSlide⟩ := standardSlides (rectangleYoung m n)
  obtain ⟨complementSlide⟩ := standardSlides (complementDiagram m n shape)
  let skew : (StandardTableau (R \ s) × HookTabloid μ) ≃ Labeling (R \ s) :=
    ((rotateStandardEquiv m n s).prodCongr (Equiv.refl (HookTabloid μ))).trans
      (complementSlide.trans (rotateFilling m n s).symm)
  let e := fixedShapeTagged (hcCoordinates rows hc₁.equiv) (hcCoordinates cols hc₂.equiv)
    rectangleSlide regular skew (rectangleHookArrays hs) (transposeHookTabloid shape)
    (splitLabeling R s hs)
  let tag := HookTabloid s × HookTabloid t × HookTabloid (rectangleYoung m n).cells × HookTabloid μ
  have occupied : Nonempty tag :=
    ⟨(Classical.choice (nonemptyHookTabloid s), Classical.choice (nonemptyHookTabloid t),
      Classical.choice (nonemptyHookTabloid (rectangleYoung m n).cells),
      Classical.choice (nonemptyHookTabloid μ))⟩
  obtain ⟨bijection, _⟩ := @cancelTag _ _ tag _ _ _ occupied e
  exact ⟨bijection⟩

end TableauFleet
