import C4PrivateCharging

/-! Exact-type and dependency audit for private charging. -/

open SimpleGraph Erdos159Research

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I T : Finset V}
    (hI : G.IsMaximumIndepSet I) (q : V) (p : V → V)
    (htrace : ∀ v, v ∈ T ↔ v ∈ I ∧ G.Adj q v)
    (hq : ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ G.Adj q a ∧ G.Adj q b)
    (hp : ∀ v ∈ T, PrivateNeighbor G I v (p v)) :
    (∃ v ∈ T, G.Adj q (p v) ∧ privateFinset G I v = {p v}) ∨
      (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ G.Adj (p u) (p v)) :=
  private_charge_alternative G hC4 hI q p htrace hq hp

example {V : Type} (G : SimpleGraph V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I : Finset V} {v p q r : V}
    (hp : PrivateNeighbor G I v p)
    (hqv : G.Adj q v) (hqp : G.Adj q p)
    (hrv : G.Adj r v) (hrp : G.Adj r p) : q = r :=
  vertex_charge_unique G hC4 hp hqv hqp hrv hrp

#print axioms Erdos159Research.twoNeighborsIn_not_mem
#print axioms Erdos159Research.twoNeighborsIn_ne_private
#print axioms Erdos159Research.private_neighbor_eq_of_charge
#print axioms Erdos159Research.privateFinset_eq_singleton_of_charge
#print axioms Erdos159Research.vertex_charge_unique
#print axioms Erdos159Research.edge_charge_unique
#print axioms Erdos159Research.representative_edge_of_avoidance
#print axioms Erdos159Research.private_charge_alternative
