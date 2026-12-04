import C4PrivateExchange

/-! Independent type and axiom check for the private-representative exchange. -/

open SimpleGraph Erdos159Research

example {V : Type} [Finite V] (G : SimpleGraph V) {I T : Finset V}
    (hI : G.IsMaximumIndepSet I) (hTI : T ⊆ I) (q : V) (p : V → V)
    (hq : q ∉ I)
    (hsupport : ∀ v ∈ I, G.Adj q v → v ∈ T)
    (hp : ∀ v ∈ T, PrivateNeighbor G I v (p v))
    (hpair : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ¬ G.Adj (p v) (p w))
    (havoid : ∀ v ∈ T, ¬ G.Adj q (p v))
    {a b : V} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hqa : G.Adj q a) (hqb : G.Adj q b) : False :=
  maximum_private_exchange_two_neighbors G hI hTI q p hq hsupport hp hpair havoid
    ha hb hab hqa hqb

#print axioms Erdos159Research.private_representatives_injective
#print axioms Erdos159Research.two_neighbors_not_private
#print axioms Erdos159Research.maximum_private_exchange
#print axioms Erdos159Research.maximum_private_exchange_two_neighbors
