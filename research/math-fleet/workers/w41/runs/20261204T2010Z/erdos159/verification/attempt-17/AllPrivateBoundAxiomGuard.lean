import C4AllPrivateBound

/-! Complete independent signatures retain the all-roots-private hypothesis. -/

open SimpleGraph Erdos159Research

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc4 : CommonNeighborUnique G) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) (p : V → V)
    (hp : ∀ v ∈ I, PrivateNeighbor G I v (p v)) :
    (Fintype.card V) ^ 2 ≤ 16 * I.card ^ 3 :=
  all_private_card_sq_le_sixteen_cube G hc4 hI p hp

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc4 : CommonNeighborUnique G) {I : Finset V}
    (hI : G.IsMaximumIndepSet I)
    (hprivate : ∀ v ∈ I, ∃ x, PrivateNeighbor G I v x) :
    (Fintype.card V) ^ 2 ≤ 16 * I.card ^ 3 :=
  all_private_card_sq_le_sixteen_cube_of_exists G hc4 hI hprivate

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc4 : ∀ ⦃a c b d : V⦄, a ≠ c →
      G.Adj a b → G.Adj c b → G.Adj a d → G.Adj c d → b = d)
    {I : Finset V} (hI : G.IsMaximumIndepSet I)
    (hprivate : ∀ v ∈ I, ∃ x, x ∉ I ∧ G.Adj v x ∧
      ∀ u ∈ I, G.Adj x u → u = v) :
    (Fintype.card V) ^ 2 ≤ 16 * I.card ^ 3 :=
  all_private_card_sq_le_sixteen_cube_of_exists G hc4 hI hprivate

#print axioms Erdos159Research.all_private_card_sq_le_sixteen_cube
#print axioms Erdos159Research.all_private_card_sq_le_sixteen_cube_of_exists
