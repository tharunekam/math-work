import C4PrivateChargeCounting

/-! Independent signature and dependency check for the finite charge budget. -/

open SimpleGraph Erdos159Research

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I J Q : Finset V}
    (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I) (p : V → V)
    (hp : ∀ v ∈ J, PrivateNeighbor G I v (p v))
    (hQ : ∀ q ∈ Q, ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ G.Adj q a ∧ G.Adj q b)
    (hsupport : ∀ q ∈ Q, ∀ v ∈ I, G.Adj q v → v ∈ J) :
    Q.card ≤ (singletonPrivateRoots G I J).card + (representativeEdgePairs G J p).card :=
  private_charge_card_bound G hC4 hI hJI p hp hQ hsupport

#print axioms Erdos159Research.private_charge_card_bound
