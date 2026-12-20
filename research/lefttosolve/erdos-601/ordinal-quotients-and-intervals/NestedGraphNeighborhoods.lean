import DominatingRayCliques

namespace OrdinalRay

open SimpleGraph Set

/-- The closed neighborhood in ambient vertex coordinates. -/
def closedGraphNeighbors {V : Type} (G : SimpleGraph V) (x : V) : Set V :=
  {y | y = x ∨ G.Adj x y}

theorem closedGraphNeighbors_symmetric {V : Type} (G : SimpleGraph V) {x y : V}
    (h : y ∈ closedGraphNeighbors G x) : x ∈ closedGraphNeighbors G y :=
  h.elim (fun eq => Or.inl eq.symm) (fun e => Or.inr e.symm)

/-- In a graph with hereditary connected domination, adjacent vertices
have comparable closed neighborhoods. Four vertices suffice to witness
any violation. -/
theorem closed_neighbors_nested_on_edges {V : Type} (G : SimpleGraph V)
    (dom : DominatedRegionsOn G Set.univ) {x y : V} (edge : G.Adj x y) :
    closedGraphNeighbors G x ⊆ closedGraphNeighbors G y ∨
    closedGraphNeighbors G y ⊆ closedGraphNeighbors G x := by
  classical
  by_contra neither
  obtain ⟨a,ax,ay⟩ := Set.not_subset.mp (fun h => neither (Or.inl h))
  obtain ⟨b,by',bx⟩ := Set.not_subset.mp (fun h => neither (Or.inr h))
  have xa : G.Adj x a := ax.elim (fun eq => (ay (eq ▸ Or.inr edge.symm)).elim) id
  have yb : G.Adj y b := by'.elim (fun eq => (bx (eq ▸ Or.inr edge)).elim) id
  let A : Set V := {a,x,y,b}
  have xA : x ∈ A := by simp [A]
  let k := (G.induce A).connectedComponentMk ⟨x,xA⟩
  let C := inducedComponentSet G A k
  obtain ⟨sub,nonempty,cuts,closed⟩ := inducedComponentSet_properties G A k
  have xc : x ∈ C := ⟨⟨x,xA⟩,rfl,rfl⟩
  have yc := closed x xc y (by simp [A]) edge
  have ac := closed x xc a (by simp [A]) xa
  have bc := closed y yc b (by simp [A]) yb
  obtain ⟨r,hr,root⟩ := dom C (Set.subset_univ _) nonempty cuts
  have member {z : V} (hz : z ∈ C) : z ∈ closedGraphNeighbors G r := by
    by_cases eq : z = r
    · exact Or.inl eq
    · exact Or.inr (root z hz eq)
  have cases : r = a ∨ r = x ∨ r = y ∨ r = b := by simpa only [A,Set.mem_insert_iff,Set.mem_singleton_iff] using sub hr
  rcases cases with eq | eq | eq | eq
  · subst r
    exact ay (closedGraphNeighbors_symmetric G (member yc))
  · subst r
    exact bx (member bc)
  · subst r
    exact ay (member ac)
  · subst r
    exact bx (closedGraphNeighbors_symmetric G (member xc))

/-- All vertices with a closed neighborhood containing that of x form a
clique. On a rayless graph this upper cone must therefore be finite. -/
theorem finite_neighborhood_upper_cone {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G) (x : V) :
    ({y : V | closedGraphNeighbors G x ⊆ closedGraphNeighbors G y} : Set V).Finite := by
  classical
  let C := {y : V | closedGraphNeighbors G x ⊆ closedGraphNeighbors G y}
  by_contra big
  have : Infinite C := Set.infinite_coe_iff.mpr big
  let e := Infinite.natEmbedding C
  let g (n : ℕ) : V := (e n).val
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  apply rayless
  refine ⟨g,inj,fun n => ?_⟩
  have mem : x ∈ closedGraphNeighbors G (g (n+1)) := (e (n+1)).property (Or.inl rfl)
  have joined : g (n+1) ∈ closedGraphNeighbors G (g n) :=
    (e n).property (closedGraphNeighbors_symmetric G mem)
  exact joined.elim (fun eq => (Nat.succ_ne_self n (inj eq)).elim) id

end OrdinalRay

#print axioms OrdinalRay.closedGraphNeighbors_symmetric
#print axioms OrdinalRay.closed_neighbors_nested_on_edges
#print axioms OrdinalRay.finite_neighborhood_upper_cone
