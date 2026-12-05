import Pattern

namespace EricksonFamily.Indexed

/-- A finite coloring with an exact palette description for every subset. -/
structure Model (R : Nat → Nat → Prop) (V C : Type) [Fintype V] [Fintype C] where
  edge : V → V → Option C
  symm : ∀ u v, edge u v = edge v u
  colored : ∀ u v, u ≠ v → ∃ z, edge u v = some z
  palette : Finset V → Finset C
  mem : ∀ S z, z ∈ palette S ↔ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ edge u v = some z
  full : palette Finset.univ = Finset.univ
  spec : ∀ S, R S.card (palette S).card

/-- Retain the graph and strengthen or change its description of the palette. -/
def ofPattern {R : Nat → Nat → Prop} {V C : Type} [Fintype V] [Fintype C]
    (p : EricksonFamily.Pattern V C) (property : ∀ S, R S.card (p.palette S).card) :
    Model R V C :=
  ⟨p.edge,p.symm,p.colored,p.palette,p.mem,p.full,property⟩

end EricksonFamily.Indexed
