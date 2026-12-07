import W868Draft.FolkmanExact
import W868Draft.FiniteColourBlocks

set_option autoImplicit false
set_option warningAsError true

namespace W868.FullChromaticLayers
open SimpleGraph
universe u

/-- Using the accepted finite Folkman construction, only the vertex-monochromatic
copy property for finite K4-free graphs remains an input. This does not assert
that such a copy exists in a specified host for arbitrary small vertex palettes. -/
theorem resistant_of_vertex_copies {X : Type u} (bound : Cardinal.{u}) (G : SimpleGraph X)
    (copies : ∀ (Y : Type u) (_ : Fintype Y) (F : SimpleGraph Y), F.CliqueFree 4 →
      ∀ (P : Type u), Cardinal.mk P < bound → ∀ paint : X → P,
        ∃ f : Y → X, (∀ a b, F.Adj a b → G.Adj (f a) (f b)) ∧
          ∀ a b, paint (f a) = paint (f b)) :
    Resistant bound G :=
  resistant_of_vertex_copies_of W868.folkman_finite_from_accepted bound G copies

end W868.FullChromaticLayers

#print axioms W868.FullChromaticLayers.resistant_of_vertex_copies
