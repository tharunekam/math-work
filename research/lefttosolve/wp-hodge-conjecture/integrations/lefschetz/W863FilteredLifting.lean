/-! A filtered quotient can descend rational lifts along a section when the induced
projector preserves the source filtration. The proof works one filtration level
at a time. Here A and B denote membership in the chosen levels. -/

namespace W863FilteredLifting

theorem section_preserves_iff_projector {E F : Type _} (u : E → F) (v : F → E)
    (A : E → Prop) (B : F → Prop) (preserves : ∀ x, A x → B (u x))
    (strict : ∀ y, B y → ∃ x, A x ∧ u x = y) :
    (∀ y, B y → A (v y)) ↔ ∀ x, A x → A (v (u x)) := by
  constructor
  · intro hs x hx
    exact hs (u x) (preserves x hx)
  · intro hp y hy
    obtain ⟨x, hx, rfl⟩ := strict y hy
    exact hp x hx

/-- The coordinates i and j embed rational vectors in the extended spaces.
The two squares commute. A rational section whose extended projector preserves
A supplies the rational lift of every vector whose image lies in B. -/
theorem rational_image_iff {V W E F : Type _} (p : V → W) (s : W → V)
    (i : V → E) (j : W → F) (u : E → F) (v : F → E)
    (section_right : ∀ w, p (s w) = w) (square : ∀ x, u (i x) = j (p x))
    (section_square : ∀ w, i (s w) = v (j w)) (A : E → Prop) (B : F → Prop)
    (preserves : ∀ x, A x → B (u x))
    (strict : ∀ y, B y → ∃ x, A x ∧ u x = y)
    (stable : ∀ x, A x → A (v (u x))) (w : W) :
    B (j w) ↔ ∃ x, p x = w ∧ A (i x) := by
  constructor
  · intro hw
    refine ⟨s w, section_right w, ?_⟩
    rw [section_square]
    exact ((section_preserves_iff_projector u v A B preserves strict).mpr stable) (j w) hw
  · rintro ⟨x, rfl, hx⟩
    rw [← square]
    exact preserves (i x) hx

end W863FilteredLifting
