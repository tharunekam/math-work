import Mathlib
import FamilySpec

namespace EricksonFamily

/-- A finite coloring with an exact palette description for every subset. -/
structure Pattern (V C : Type) [Fintype V] [Fintype C] where
  edge : V → V → Option C
  symm : ∀ u v, edge u v = edge v u
  colored : ∀ u v, u ≠ v → ∃ z, edge u v = some z
  palette : Finset V → Finset C
  mem : ∀ S z, z ∈ palette S ↔ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ edge u v = some z
  full : palette Finset.univ = Finset.univ
  spec : ∀ S, Spec S.card (palette S).card

end EricksonFamily
