import FiniteFullIndependentSelection
import InitialOrdinalBlockCardinality
import OrdinalCopyTransport

/-! Independent sets in well-orders with finitely many infinite initial blocks. -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

/-- Every order with such a presentation satisfies the registered ray partition relation. -/
theorem at_finite_initial_presentation {X : Type} {r : X → X → Prop} [IsWellOrder X r]
    (model : FiniteInitialPresentation X r) :
    Erdos601.HasPathOrIndepSetOfType (Ordinal.type r) := by
  classical
  letI : Fintype model.Idx := model.finite
  have inf (i : model.Idx) : ℵ₀ ≤ #(range (model.put i)) :=
    (model.infinite i).trans_eq (model.block_cardinality i).symm
  apply ordinal_of_full_copy r _ rfl
  intro G nr
  obtain ⟨P, indep, full⟩ := full_independent_selection_in_finite_family G nr
    (fun i => range (model.put i)) model.disjoint inf
  exact ⟨P, indep, model.order_copy_of_full_intersections P full⟩

end OrdinalRay

#print axioms OrdinalRay.at_finite_initial_presentation
