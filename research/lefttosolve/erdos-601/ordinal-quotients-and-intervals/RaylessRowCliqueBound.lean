import SmallPairLists
import SeparatedRaylessReservoirs
import RowInteraction

namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- Finite vertex lists witnessing raylessness project to row lists of size at most κ. -/
theorem row_interaction_small_lists {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V))
    (rayless : ¬ HasRay G) :
    ∃ T : I → Set I, (∀ i, #(T i) ≤ κ) ∧
      ∀ i j, (rowInteraction G).Adj i j → j ∈ T i ∨ i ∈ T j := by
  classical
  obtain ⟨F,cover⟩ := finite_edge_lists_of_rayless G rayless
  let part (i : I) (v : V) : Set I :=
    (fun z : I ×ₗ V => (ofLex z).1) '' (F (toLex (i,v)) : Set (I ×ₗ V))
  let T (i : I) := ⋃ v : V, part i v
  have tsmall (i : I) : #(T i) ≤ κ := by
    apply mk_iUnion_le_infinite_cardinal infinite width
    intro v
    exact Cardinal.mk_image_le.trans
      ((Cardinal.lt_aleph0_iff_set_finite.mpr (F (toLex (i,v))).finite_toSet).le.trans infinite)
  refine ⟨T,tsmall,?_⟩
  rintro i j ⟨_,v,w,adj⟩
  rcases cover _ _ adj with h | h
  · exact Or.inl (Set.mem_iUnion.mpr ⟨v,toLex (j,w),h,rfl⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨w,toLex (i,v),h,rfl⟩)

/-- Bound the size of every clique of interacting rows, allowing arbitrary
degrees in the original rayless graph and singular row widths. -/
theorem interacting_clique_cardinal_bound {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V))
    (rayless : ¬ HasRay G) (J : Set I) (clique : (rowInteraction G).IsClique J) :
    #J ≤ Order.succ κ := by
  obtain ⟨T,tsmall,cover⟩ := row_interaction_small_lists infinite width G rayless
  let S (i : J) : Set J := Subtype.val ⁻¹' T i.val
  have small (i : J) : #(S i) ≤ κ := by
    let e : S i ↪ T i.val := ⟨fun z => ⟨z.val.val,z.property⟩,
      fun x y eq => Subtype.ext (Subtype.ext (congrArg (fun z : T i.val => z.val) eq))⟩
    exact ((Cardinal.le_def _ _).2 ⟨e⟩).trans (tsmall i)
  apply small_pair_lists_cardinal_bound infinite S small
  intro i j ne
  exact cover i j (clique i.property j.property (fun eq => ne (Subtype.ext eq)))

end OrdinalRay

#print axioms OrdinalRay.row_interaction_small_lists
#print axioms OrdinalRay.interacting_clique_cardinal_bound
