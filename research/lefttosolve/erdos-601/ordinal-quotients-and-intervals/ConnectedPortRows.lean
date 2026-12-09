import ConnectedRowRays
import RowInteraction

/-! # Paths between external edge endpoints of a row -/

namespace OrdinalRay

open SimpleGraph Set Ordinal Cardinal
open scoped Cardinal

/-- Two external edge endpoints in this row can be joined without leaving it.
The property imposes no connectivity condition on vertices which do not
meet another row. -/
def PortsConnected {I V : Type} (G : SimpleGraph (I ×ₗ V)) (i : I) : Prop :=
  ∀ x y : V, (∃ j : I, j ≠ i ∧ ∃ z : V, G.Adj (toLex (i,x)) (toLex (j,z))) →
    (∃ j : I, j ≠ i ∧ ∃ z : V, G.Adj (toLex (i,y)) (toLex (j,z))) →
    (G.comap (fun z : V => toLex (i,z))).Reachable x y

/-- A ray in the row interaction graph lifts whenever every row along
that ray has internally connected external endpoints. -/
theorem lift_ray_through_connected_ports {I V : Type} (G : SimpleGraph (I ×ₗ V))
    (r : ℕ → I) (inj : Function.Injective r) (edges : ∀ n, (rowInteraction G).Adj (r n) (r (n+1)))
    (ports : ∀ n, PortsConnected G (r n)) : HasRay G := by
  classical
  choose leave arrive cross using (fun n => (edges n).2)
  let enter : ℕ → V := fun n => Nat.casesOn n (leave 0) (fun k => arrive k)
  apply hasRay_of_linked_rows G r inj enter leave
  · intro n
    cases n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k =>
      apply ports (k+1)
      · exact ⟨r k,(edges k).1,leave k,(cross k).symm⟩
      · exact ⟨r (k+2),(edges (k+1)).1.symm,arrive (k+1),cross (k+1)⟩
  · exact cross

/-- At the first open ordinal, a graph witnessing a negative answer has
at most countably many rows for which the external endpoints all lie in
one connected component of their row. -/
theorem countably_many_connected_port_rows {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G)
    (largeRows : (ω_ 1) ^ (ω + 1) ≤ typeLT V)
    (noFull : (ω_ 1) ^ (ω + 2 : Ordinal.{0}) ∉ independentSpectrum G) :
    #({i : I | PortsConnected G i} : Set I) < ℵ₁ := by
  apply lt_of_not_ge
  intro many
  let J := {i : I | PortsConnected G i}
  obtain ⟨f,inj,edge⟩ := interactions_ray_on_uncountable_rows_at_ehm G rayless largeRows noFull J many
  exact rayless (lift_ray_through_connected_ports G (fun n => (f n).val)
    (Subtype.val_injective.comp inj) edge (fun n => (f n).property))

end OrdinalRay

#print axioms OrdinalRay.PortsConnected
#print axioms OrdinalRay.lift_ray_through_connected_ports
#print axioms OrdinalRay.countably_many_connected_port_rows
