prelude
import Init.Data.List.Lemmas
import Init.Classical
import Init.Tactics

namespace W247.Tetrahedron

/-- The fourth triple in a signed tetrahedron must be collinear if its three
points lie in a plane missing the opposite intersection point. The proof uses
only line closure, the existence of a plane through a triple, and uniqueness
of the plane through a noncollinear triple. -/
theorem fourthTriple
    {Point Plane : Type} (inside : Plane → Point → Prop)
    (collinear : Point → Point → Point → Prop)
    (lineClosed : ∀ {P u v w}, inside P u → inside P v → collinear u v w → inside P w)
    (hasPlane : ∀ a b x, ∃ Q, inside Q a ∧ inside Q b ∧ inside Q x)
    (uniquePlane : ∀ {P Q a b c}, ¬collinear a b c →
      inside P a → inside P b → inside P c →
      inside Q a → inside Q b → inside Q c → Q = P)
    {P : Plane} {a b c x y z : Point}
    (ha : inside P a) (hb : inside P b) (hc : inside P c) (outside : ¬inside P x)
    (axy : collinear a x y) (bxz : collinear b x z) (yzc : collinear y z c) :
    collinear a b c := by
  apply Classical.byContradiction
  intro missing
  obtain ⟨Q, qa, qb, qx⟩ := hasPlane a b x
  have qy := lineClosed qa qx axy
  have qz := lineClosed qb qx bxz
  have qc := lineClosed qy qz yzc
  have equal := uniquePlane missing ha hb hc qa qb qc
  exact outside (equal ▸ qx)

#print axioms fourthTriple
end W247.Tetrahedron
