import BoundedEdgeListColoring
import RaylessRowCliqueBound
import Mathlib.SetTheory.Cardinal.Pigeonhole

namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- The interaction graph of rayless rows of width at most κ is properly
colorable with κ⁺ colors, however many rows there are. -/
theorem color_interacting_rows {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V))
    (rayless : ¬ HasRay G) :
    ∃ c : I → (Order.succ κ).ord.ToType, ∀ i j, (rowInteraction G).Adj i j → c i ≠ c j := by
  obtain ⟨T,small,cover⟩ := row_interaction_small_lists infinite width G rayless
  apply coloring_of_bounded_edge_lists infinite _ (rowInteraction G) T small cover
  simpa only [Cardinal.mk_toType,Cardinal.card_ord] using Order.lt_succ κ

/-- Any selected family whose cardinal cofinality exceeds κ⁺ contains a
full-cardinality subfamily with no edges between distinct rows. -/
theorem noninteracting_rows_of_large_cofinality {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G)
    (J : Set I) (large : Order.succ κ < (#J).ord.cof) :
    ∃ S : Set I, S ⊆ J ∧ #S = #J ∧ (rowInteraction G).IsIndepSet S := by
  obtain ⟨c,proper⟩ := color_interacting_rows infinite width G rayless
  have infJ : ℵ₀ ≤ #J := infinite.trans ((Order.lt_succ κ).le.trans
    (large.le.trans (Ordinal.cof_ord_le _)))
  have narrow : #((Order.succ κ).ord.ToType) < (#J).ord.cof := by simpa using large
  obtain ⟨a,S,sub,full,mono⟩ := Cardinal.infinite_pigeonhole_set
    (fun i : J => c i.val) (#J) le_rfl infJ narrow
  refine ⟨S,sub,le_antisymm (Cardinal.mk_le_mk_of_subset sub) full,?_⟩
  intro i hi j hj _ edge
  exact proper i j edge ((mono hi).trans (mono hj).symm)

end OrdinalRay

#print axioms OrdinalRay.color_interacting_rows
#print axioms OrdinalRay.noninteracting_rows_of_large_cofinality
