import C4IndependentCounting

/-! Independent type and axiom checks for the research helpers. -/

open SimpleGraph Erdos159Research

example {V : Type} (G : SimpleGraph V) :
    (¬ (cycleGraph 4).IsContained G) ↔
      (∀ ⦃a c b d : V⦄, a ≠ c → G.Adj a b → G.Adj c b →
        G.Adj a d → G.Adj c d → b = d) :=
  not_cycleFour_contained_iff G

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hC4 : ¬ (cycleGraph 4).IsContained G)
    (I : Finset V) (hI : G.IsMaximumIndepSet I) :
    Fintype.card V ≤ 3 * I.card + I.card.choose 2 :=
  maximum_independent_count_bound G hC4 hI

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) :
    Fintype.card V ≤ 3 * G.indepNum + G.indepNum.choose 2 :=
  indepNum_count_bound G hC4

#print axioms Erdos159Research.cycleFour_contained_of_edges
#print axioms Erdos159Research.not_cycleFour_contained_iff
#print axioms Erdos159Research.maximum_independent_dominates
#print axioms Erdos159Research.private_neighbors_adj
#print axioms Erdos159Research.neighbor_clique_card_le_two
#print axioms Erdos159Research.privateFinset_card_le_two
#print axioms Erdos159Research.commonFinset_card_le_one
#print axioms Erdos159Research.maximum_independent_count_bound
#print axioms Erdos159Research.indepNum_count_bound
