import HookContentAlgorithm

/-! # Signed-grid interface for both directions of bounded hook–content sliding -/

namespace TableauFleet

def hcContentGrid {shape : YoungDiagram} {k : ℕ}
    (content : HCSignedContent k shape.cells) (c : Cell) : ℤ :=
  if hc : c ∈ shape.cells then (content ⟨c,hc⟩).val else 1

def hcHookGrid {shape : YoungDiagram} (hook : HCSignedHook shape.cells) (c : Cell) : ℤ :=
  if hc : c ∈ shape.cells then (hook ⟨c,hc⟩).val else 0

def hcTableauGrid {shape : YoungDiagram} {k : ℕ} (t : HCTableau shape k) (c : Cell) : ℤ :=
  t.entry c.1 c.2

/-- Both coordinates of the actual algorithms, including their behavior
off the shape and the hook reset in the inverse direction. -/
structure HCTraceEquiv (shape : YoungDiagram) (k : ℕ) where
  equiv : HCSignedContent k shape.cells ≃ HCTableau shape k × HCSignedHook shape.cells
  forward : ∀ content, hcForward shape.cells (hcContentGrid content) =
    (hcTableauGrid (equiv content).1, hcHookGrid (equiv content).2)
  backward : ∀ (t : HCTableau shape k) (hook : HCSignedHook shape.cells),
    hcBackward shape.cells (hcTableauGrid t) (hcHookGrid hook) =
      some (hcContentGrid (equiv.symm (t,hook)), fun _ => 0)

end TableauFleet
