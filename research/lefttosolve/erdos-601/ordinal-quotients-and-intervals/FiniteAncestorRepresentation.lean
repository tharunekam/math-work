import NestedGraphNeighborhoods

namespace OrdinalRay

open Set SimpleGraph

/-- An order of ancestry directed toward the roots. Each vertex has
finitely many ancestors and these form a chain. -/
structure FiniteAncestorOrder (V : Type) extends PartialOrder V where
  upper_chain : ∀ x y z, le x y → le x z → le y z ∨ le z y
  upper_finite : ∀ x, ({y | le x y} : Set V).Finite

/-- Comparable distinct points are the edges of the forest's transitive closure. -/
def FiniteAncestorOrder.graph {V : Type} (t : FiniteAncestorOrder V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (t.le x y ∨ t.le y x)
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

/-- A rayless graph with hereditary connected domination is exactly
the comparability graph of a forest order on the same vertices.
Equal closed neighborhoods are ordered using the given linear order. -/
theorem forest_order_of_dominated_rayless {V : Type} [LinearOrder V] (G : SimpleGraph V)
    (dom : DominatedRegionsOn G Set.univ) (rayless : ¬ HasRay G) :
    ∃ t : FiniteAncestorOrder V, t.graph = G := by
  classical
  let N := closedGraphNeighbors G
  let R (x y : V) := N x ⊆ N y ∧ (N x = N y → x ≤ y)
  have refl (x : V) : R x x := ⟨Subset.rfl,fun _ => le_rfl⟩
  have trans (x y z : V) (xy : R x y) (yz : R y z) : R x z := by
    refine ⟨xy.1.trans yz.1,fun eq => ?_⟩
    have rev : N z ⊆ N x := eq.ge
    exact (xy.2 (Set.Subset.antisymm xy.1 (yz.1.trans rev))).trans
      (yz.2 (Set.Subset.antisymm yz.1 (rev.trans xy.1)))
  have anti (x y : V) (xy : R x y) (yx : R y x) : x = y := by
    have eq := Set.Subset.antisymm xy.1 yx.1
    exact le_antisymm (xy.2 eq) (yx.2 eq.symm)
  have compare {x y : V} (e : G.Adj x y) : R x y ∨ R y x := by
    by_cases eq : N x = N y
    · rcases le_total x y with hx | hy
      · exact Or.inl ⟨eq.le,fun _ => hx⟩
      · exact Or.inr ⟨eq.ge,fun _ => hy⟩
    · rcases closed_neighbors_nested_on_edges G dom e with fwd | rev
      · exact Or.inl ⟨fwd,fun h => (eq h).elim⟩
      · exact Or.inr ⟨rev,fun h => (eq h.symm).elim⟩
  have linked {x y : V} (xy : R x y) (ne : x ≠ y) : G.Adj x y := by
    have h : x ∈ closedGraphNeighbors G y := xy.1 (Or.inl rfl)
    exact h.elim (fun eq => (ne eq).elim) (fun e => e.symm)
  let t : FiniteAncestorOrder V := {
    le := R
    lt := fun x y => R x y ∧ ¬ R y x
    le_refl := refl
    le_trans := trans
    le_antisymm := anti
    upper_chain := by
      intro x y z xy xz
      by_cases eq : y = z
      · exact Or.inl (eq ▸ refl y)
      · have hy : x ∈ closedGraphNeighbors G y := xy.1 (Or.inl rfl)
        have h : y ∈ closedGraphNeighbors G z := xz.1 (closedGraphNeighbors_symmetric G hy)
        exact compare (h.elim (fun bad => (eq bad).elim) (fun e => e.symm))
    upper_finite := fun x => (finite_neighborhood_upper_cone G rayless x).subset (fun _ h => h.1) }
  refine ⟨t,?_⟩
  ext x y
  constructor
  · rintro ⟨ne,xy | yx⟩
    · exact linked xy ne
    · exact (linked yx ne.symm).symm
  · intro e
    exact ⟨e.ne,compare e⟩

end OrdinalRay

#print axioms OrdinalRay.forest_order_of_dominated_rayless
