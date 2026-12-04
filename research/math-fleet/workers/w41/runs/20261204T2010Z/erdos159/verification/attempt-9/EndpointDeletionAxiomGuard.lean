import C4EndpointDeletion

/-! Full type guards and axiom reports for the proved endpoint-deletion bound. -/

open SimpleGraph Erdos159Research

universe u

example {V : Type u} (G : SimpleGraph V) {B : Finset V}
    (E : Finset (Sym2 V))
    (hcover : ∀ v ∈ B, ∀ w ∈ B, G.Adj v w → s(v, w) ∈ E) :
    ∃ J : Finset V, J ⊆ B ∧ G.IsIndepSet J ∧ B.card ≤ J.card + E.card :=
  exists_independent_subset_card_add_edgeFamily G E hcover

example {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) :
    ∃ J : Finset V, J ⊆ B ∧ G.IsIndepSet J ∧
      B.card ≤ J.card + (G.induce (↑B : Set V)).edgeFinset.card :=
  exists_independent_subset_card_add_induced_edges G B

example {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {I B T : Finset V}
    (hI : G.IsMaximumIndepSet I) (hIB : Disjoint I B) (hTI : T ⊆ I)
    (hsupport : ∀ v ∈ I, ∀ w ∈ B, G.Adj v w → v ∈ T) :
    B.card ≤ T.card + (G.induce (↑B : Set V)).edgeFinset.card :=
  maximum_independent_exchange_card_add_edges G hI hIB hTI hsupport

example {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {I B T : Finset V}
    (hI : G.IsMaximumIndepSet I) (hIB : Disjoint I B) (hTI : T ⊆ I)
    (hsupport : ∀ v ∈ I, ∀ w ∈ B, G.Adj v w → v ∈ T) :
    B.card - (G.induce (↑B : Set V)).edgeFinset.card ≤ T.card :=
  maximum_independent_exchange_sub_edges G hI hIB hTI hsupport

#print axioms Erdos159Research.exists_independent_subset_card_add_edgeFamily
#print axioms Erdos159Research.exists_independent_subset_card_add_induced_edges
#print axioms Erdos159Research.maximum_independent_exchange_card_add_edges
#print axioms Erdos159Research.maximum_independent_exchange_sub_edges
