import RaylessComponentInduction

namespace OrdinalRay

open Set SimpleGraph

/-- An edge of a rayless graph belongs to a finite list at one of its endpoints.
This proof pastes finite lists over components. Restoring a vertex adds one name
to each previously constructed list. -/
theorem finite_edge_lists_of_rayless {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G) :
    ∃ F : V → Finset V, ∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y := by
  classical
  let P (S : Set V) := ∃ F : V → Finset V,
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → y ∈ F x ∨ x ∈ F y
  have components : ClosedUnderComponents G P := by
    intro S good
    choose F cover using good
    let H := G.induce S
    let f (x : V) := if hx : x ∈ S then F (H.connectedComponentMk ⟨x,hx⟩) x else ∅
    refine ⟨f,?_⟩
    intro x hx y hy edge
    let a : S := ⟨x,hx⟩
    let b : S := ⟨y,hy⟩
    have same := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show H.Adj a b from edge)
    have ax : x ∈ inducedComponentSet G S (H.connectedComponentMk a) := ⟨a,rfl,rfl⟩
    have by' : y ∈ inducedComponentSet G S (H.connectedComponentMk a) := ⟨b,same.symm,rfl⟩
    have fx : f x = F (H.connectedComponentMk a) x := by simp [f,hx,a]
    have fy : f y = F (H.connectedComponentMk b) y := by simp [f,hy,b]
    rw [fx,fy,← same]
    exact cover (H.connectedComponentMk a) x ax y by' edge
  have restore (S : Set V) (v : V) (ih : P (S \ {v})) : P S := by
    obtain ⟨F,cover⟩ := ih
    refine ⟨fun x => insert v (F x),?_⟩
    intro x hx y hy edge
    by_cases xv : x = v
    · exact Or.inr (by simp [xv])
    by_cases yv : y = v
    · exact Or.inl (by simp [yv])
    exact (cover x ⟨hx,xv⟩ y ⟨hy,yv⟩ edge).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
  obtain ⟨F,cover⟩ := rayless_component_induction G rayless P components restore Set.univ
  exact ⟨F,fun x y => cover x trivial y trivial⟩

end OrdinalRay

#print axioms OrdinalRay.finite_edge_lists_of_rayless
