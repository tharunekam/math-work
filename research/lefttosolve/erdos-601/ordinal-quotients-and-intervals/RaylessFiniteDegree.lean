import RaylessComponentInduction

namespace OrdinalRay

open Set SimpleGraph

/-- Every nonempty induced subgraph of a rayless graph has a vertex
with only finitely many neighbors inside that subgraph. -/
theorem finite_internal_degree_of_rayless {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (S : Set V) (nonempty : S.Nonempty) : ∃ x ∈ S, (G.neighborSet x ∩ S : Set V).Finite := by
  classical
  let P (T : Set V) := T.Nonempty → ∃ x ∈ T, (G.neighborSet x ∩ T : Set V).Finite
  have pieces : ClosedUnderComponents G P := by
    intro T all ⟨v,hv⟩
    let k := (G.induce T).connectedComponentMk ⟨v,hv⟩
    obtain ⟨sub,ne,_,closed⟩ := inducedComponentSet_properties G T k
    obtain ⟨x,hx,small⟩ := all k ne
    exact ⟨x,sub hx,small.subset (fun y hy => ⟨hy.1,closed x hx y hy.2 hy.1⟩)⟩
  have restore (T : Set V) (r : V) (old : P (T \ {r})) : P T := by
    intro ne
    by_cases others : (T \ {r}).Nonempty
    · obtain ⟨x,hx,small⟩ := old others
      refine ⟨x,hx.1,(small.insert r).subset ?_⟩
      intro y hy
      by_cases eq : y = r
      · exact Or.inl eq
      · exact Or.inr ⟨hy.1,hy.2,eq⟩
    · obtain ⟨x,hx⟩ := ne
      refine ⟨x,hx,(Set.finite_singleton r).subset ?_⟩
      intro y hy
      by_contra diff
      exact others ⟨y,hy.2,diff⟩
  exact rayless_component_induction G rayless P pieces restore S nonempty

end OrdinalRay

#print axioms OrdinalRay.finite_internal_degree_of_rayless
