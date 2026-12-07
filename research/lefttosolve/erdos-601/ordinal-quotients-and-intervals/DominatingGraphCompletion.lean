import DominatingVertexRestore

namespace OrdinalRay

open Set SimpleGraph

/-- The component sets in ambient coordinates are pairwise disjoint. -/
theorem induced_components_eq_of_common {V : Type} (G : SimpleGraph V) (S : Set V)
    {k l : (G.induce S).ConnectedComponent} {x : V} (hx : x ∈ inducedComponentSet G S k)
    (hy : x ∈ inducedComponentSet G S l) : k = l := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,eq⟩ := hy
  have same : v = u := Subtype.ext eq
  subst v
  exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hu hv

/-- Assemble independent supergraphs of the components without introducing
new paths or connected regions across different parts. -/
theorem dominatingCompletion_components {V : Type} (G : SimpleGraph V) :
    ClosedUnderComponents G (DominatingCompletionOn G) := by
  classical
  intro S all
  let P := inducedComponentSet G S
  have each (k : (G.induce S).ConnectedComponent) : ∃ K : SimpleGraph V,
      (∀ x ∈ P k, ∀ y ∈ P k, G.Adj x y → K.Adj x y) ∧ ¬ HasRayIn K (P k) ∧
      DominatedRegionsOn K (P k) := all k
  choose K contain no dom using each
  let H : SimpleGraph V := {
    Adj := fun x y => ∃ k, x ∈ P k ∧ y ∈ P k ∧ (K k).Adj x y
    symm := ⟨fun _ _ ⟨k,hx,hy,e⟩ => ⟨k,hy,hx,e.symm⟩⟩
    loopless := ⟨by rintro x ⟨k,_,_,e⟩; exact e.ne rfl⟩ }
  have localEdge {k} {x y : V} (hx : x ∈ P k) (e : H.Adj x y) : y ∈ P k ∧ (K k).Adj x y := by
    obtain ⟨l,hl,hy,ed⟩ := e
    have same : l = k := induced_components_eq_of_common G S hl hx
    subst l
    exact ⟨hy,ed⟩
  have part {x : V} (hx : x ∈ S) : x ∈ P ((G.induce S).connectedComponentMk ⟨x,hx⟩) :=
    ⟨⟨x,hx⟩,rfl,rfl⟩
  refine ⟨H,?_,?_,?_⟩
  · intro x hx y hy e
    let k := (G.induce S).connectedComponentMk ⟨x,hx⟩
    have ax : x ∈ P k := part hx
    have by' : y ∈ P k := (inducedComponentSet_properties G S k).2.2.2 x ax y hy e
    exact ⟨k,ax,by',contain k x ax y by' e⟩
  · rintro ⟨f,inj,inside,edges⟩
    let k := (G.induce S).connectedComponentMk ⟨f 0,inside 0⟩
    have same (n : ℕ) : f n ∈ P k := by
      induction n with
      | zero => exact part (inside 0)
      | succ n ih => exact (localEdge ih (edges n)).1
    exact no k ⟨f,inj,same,fun n => (localEdge (same n) (edges n)).2⟩
  · intro A sub ne cuts
    obtain ⟨x,hx⟩ := ne
    let k := (G.induce S).connectedComponentMk ⟨x,sub hx⟩
    have ax : x ∈ P k := part (sub hx)
    have incl : A ⊆ P k := connected_region_subset_of_closed H cuts ⟨x,hx,ax⟩
      (fun _ hu _ _ e => (localEdge hu.2 e).1)
    have inK : ConnectedCutsOn (K k) A := by
      intro B inc both rest
      obtain ⟨u,hu,v,hv,e⟩ := cuts B inc both rest
      exact ⟨u,hu,v,hv,(localEdge (incl (inc hu)) e).2⟩
    obtain ⟨r,hr,root⟩ := dom k A incl ⟨x,hx⟩ inK
    exact ⟨r,hr,fun y hy diff => ⟨k,incl hr,incl hy,root y hy diff⟩⟩

/-- Every rayless simple graph has a rayless supergraph on exactly the
same vertices in which every nonempty connected induced subgraph has
a dominating vertex. -/
theorem rayless_dominating_completion {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ ¬ HasRay H ∧ DominatedRegionsOn H Set.univ := by
  obtain ⟨H,inc,no,dom⟩ := rayless_component_induction G rayless (DominatingCompletionOn G)
    (dominatingCompletion_components G) (dominatingCompletion_restore G) Set.univ
  refine ⟨H,fun x y e => inc x trivial y trivial e,?_,dom⟩
  rintro ⟨f,inj,e⟩
  exact no ⟨f,inj,fun _ => trivial,e⟩

end OrdinalRay

#print axioms OrdinalRay.induced_components_eq_of_common
#print axioms OrdinalRay.dominatingCompletion_components
#print axioms OrdinalRay.rayless_dominating_completion
