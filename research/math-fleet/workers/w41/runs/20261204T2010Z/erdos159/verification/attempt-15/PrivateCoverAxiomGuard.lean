import C4PrivateCover

/-! Exact full types and axiom reports for the restricted all-private cover. -/

open SimpleGraph Erdos159Research

universe u

example {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) :
    (I.biUnion (privateFinset G I)).card + (singletonPrivateRoots G I I).card ≤
      2 * I.card :=
  private_union_add_singletons_le_twice G hC4 hI

example {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) (p : V → V)
    (hp : ∀ v ∈ I, PrivateNeighbor G I v (p v)) :
    Fintype.card V ≤ 3 * I.card + (representativeEdgePairs G I p).card :=
  all_private_card_le_three_mul_add_edges G hC4 hI p hp

#print axioms Erdos159Research.private_union_add_singletons_le_twice
#print axioms Erdos159Research.all_private_card_le_three_mul_add_edges
