import C4ExactSphereMatching

/-! Independent checks of the restricted sphere interface and axiom dependencies. -/

open Finset SimpleGraph Erdos159Research

example {V : Type} (G : SimpleGraph V) (S : Finset V) (v : V) :
    exactSecondNeighborSphere G S v ⊆ S :=
  exactSecondNeighborSphere_subset G S v

example {V : Type} (G : SimpleGraph V) (S : Finset V) (v : V)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h5 : ¬ (cycleGraph 5).IsContained G)
    {T : Finset V} (hT : T ⊆ exactSecondNeighborSphere G S v)
    {x : V} (hx : x ∈ exactSecondNeighborSphere G S v) :
    (neighborsInFinset G T x).card ≤ 1 :=
  exactSecondNeighborSphere_degree_le_one G S v h4 h5 hT hx

#print axioms Erdos159Research.mem_exactSecondNeighborSphere
#print axioms Erdos159Research.exactSecondNeighborSphere_subset
#print axioms Erdos159Research.exactSecondNeighborSphere_unique_parent
#print axioms Erdos159Research.exactSecondNeighborSphere_edge_same_parent
#print axioms Erdos159Research.exactSecondNeighborSphere_degree_le_one
