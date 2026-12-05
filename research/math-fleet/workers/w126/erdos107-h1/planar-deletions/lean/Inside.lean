import Lean

/-! A positive area test supplies exact integral barycentric coefficients. -/

namespace W126PlanarTriangle
abbrev P := Int × Int

def area (a b c : P) : Int :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def interior (a b c x : P) : Prop :=
  ∃ u v w : Int, 0 < u ∧ 0 < v ∧ 0 < w ∧
    (u+v+w)*x.1 = u*a.1+v*b.1+w*c.1 ∧
    (u+v+w)*x.2 = u*a.2+v*b.2+w*c.2

theorem area_center (a b c x : P)
    (ha : 0 < area b c x) (hb : 0 < area c a x) (hc : 0 < area a b x) :
    interior a b c x := by
  refine ⟨area b c x, area c a x, area a b x, ha, hb, hc, ?_, ?_⟩ <;>
    simp only [area] <;> grind

#print axioms area_center
end W126PlanarTriangle
