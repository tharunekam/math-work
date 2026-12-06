import W863RegisteredScheme
import Other.AlgebraicGeometry.ComplexPointClosedPointEquiv
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.Topology.Connected.Basic

/-! Recover Zariski connectedness of the realized scheme from the registered
connected complex point set. Closed complex points are dense in a finite-type
complex scheme. The map from analytic points to scheme points is continuous. -/

namespace W863ConnectedScheme

open CategoryTheory AlgebraicGeometry
open OMA.S_wp_hodge_conjecture

theorem continuous_underlying (B : Over (Spec (CommRingCat.of ℂ))) :
    Continuous (fun z : ComplexPoint B => z.underlying) :=
  continuous_def.mpr fun U hU => Point.isOpen_overOpen ⟨U, hU⟩

theorem range_underlying (B : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType B.hom] :
    Set.range (fun z : ComplexPoint B => z.underlying) = closedPoints B.left := by
  let e := ComplexPoint.complexPointEquivClosedPoint B
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (e z).property
  · intro hx
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

theorem denseRange_underlying (B : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType B.hom] :
    DenseRange (fun z : ComplexPoint B => z.underlying) := by
  let : JacobsonSpace B.left := LocallyOfFiniteType.jacobsonSpace B.hom
  change Dense (Set.range (fun z : ComplexPoint B => z.underlying))
  rw [range_underlying, dense_iff_closure_eq, closure_closedPoints]

theorem connected_of_points (B : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType B.hom]
    [ConnectedSpace (ComplexPoint B)] : ConnectedSpace B.left where
  toPreconnectedSpace := (denseRange_underlying B).preconnectedSpace (continuous_underlying B)
  toNonempty := Nonempty.map (fun z : ComplexPoint B => z.underlying) inferInstance

theorem exists_connected_projective_scheme {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) :
    ∃ B : Over (Spec (CommRingCat.of ℂ)), IsProjective B.hom ∧ IsReduced B.left ∧
      ConnectedSpace B.left ∧ Nonempty (ComplexPoint B ≃ₜ X) := by
  obtain ⟨B, proj, red, ⟨e⟩⟩ := W863RegisteredScheme.exists_projective_scheme hX.1
  let : IsProjective B.hom := proj
  let : ConnectedSpace (ComplexPoint B) :=
    e.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp hX.2.1)
  exact ⟨B, proj, red, connected_of_points B, ⟨e⟩⟩

end W863ConnectedScheme
