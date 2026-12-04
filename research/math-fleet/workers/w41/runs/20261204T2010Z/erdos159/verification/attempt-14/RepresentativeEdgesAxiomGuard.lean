import C4RepresentativeEdges

/-! Independent signatures for the actual representative graph and charge estimate. -/

open SimpleGraph Erdos159Research

example {V : Type} (G : SimpleGraph V) {J A : Finset V} {p : V → V} :
    A ∈ representativeEdgePairs G J p ↔
      A ∈ J.powersetCard 2 ∧
        ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj (p u) (p v) :=
  mem_representativeEdgePairs G

example {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (p : V → V) :
    (representativeEdgePairs G J p).card = (representativeGraph G J p).edgeFinset.card :=
  representativeEdgePairs_card_eq G J p

example {V : Type} (G : SimpleGraph V) {I J : Finset V}
    (hC4 : ¬ (cycleGraph 4).IsContained G) (hJI : J ⊆ I) (p : V → V)
    (hp : ∀ v ∈ J, PrivateNeighbor G I v (p v)) :
    (representativeEdgePairs G J p).card ^ 2 ≤ J.card ^ 3 :=
  representativeEdgePairs_card_sq_le G hC4 hJI p hp

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I J Q : Finset V}
    (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I) (p : V → V)
    (hp : ∀ v ∈ J, PrivateNeighbor G I v (p v))
    (hQ : ∀ q ∈ Q, ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ G.Adj q a ∧ G.Adj q b)
    (hsupport : ∀ q ∈ Q, ∀ v ∈ I, G.Adj q v → v ∈ J) :
    (Q.card - J.card) ^ 2 ≤ J.card ^ 3 :=
  private_charge_card_sq_bound G hC4 hI hJI p hp hQ hsupport

#print axioms Erdos159Research.mem_representativeEdgePairs
#print axioms Erdos159Research.representativeEdgePairs_card_eq
#print axioms Erdos159Research.representativeGraph_commonNeighborUnique
#print axioms Erdos159Research.representativeEdgePairs_card_sq_le
#print axioms Erdos159Research.private_charge_card_sq_bound
