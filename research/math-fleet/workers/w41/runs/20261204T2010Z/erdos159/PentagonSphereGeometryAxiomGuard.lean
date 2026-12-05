import C4PentagonSphereGeometry

/-! Signature and axiom checks for C4PentagonSphereGeometry. -/

open SimpleGraph Finset Erdos159Research

example {V : Type} (G : SimpleGraph V) (S : Finset V) (v : V)
    (h4 : ¬ (cycleGraph 4).IsContained G) :
    ((neighborsInFinset G S v : Finset V) : Set V).PairwiseDisjoint
      (secondNeighborBranch G S v) :=
  secondNeighborBranches_pairwiseDisjoint G S v h4

example {V : Type} (G : SimpleGraph V) (S : Finset V) (v : V)
    (h3 : G.CliqueFree 3) (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained G) :
    G.IsIndepSet (secondNeighborSphere G S v) :=
  secondNeighborSphere_independent G S v h3 h4 h5

example {V : Type} (G : SimpleGraph V) (S : Finset V) (v : V)
    (h3 : G.CliqueFree 3) {x : V} (hx : x ∈ secondNeighborSphere G S v) :
    ¬ G.Adj v x :=
  secondNeighborSphere_not_adj G S v h3 hx

#print axioms Erdos159Research.mem_secondNeighborBranch
#print axioms Erdos159Research.mem_secondNeighborSphere
#print axioms Erdos159Research.center_notMem_secondNeighborSphere
#print axioms Erdos159Research.secondNeighborSphere_not_adj
#print axioms Erdos159Research.secondNeighborBranches_pairwiseDisjoint
#print axioms Erdos159Research.cycleFive_contained_of_edges
#print axioms Erdos159Research.secondNeighborSphere_independent_of_no_triangle_pentagon
#print axioms Erdos159Research.secondNeighborSphere_independent
