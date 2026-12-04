import C4EdgeBound

/-! Independent signatures for the neighbor-pair and actual edge budgets. -/

open SimpleGraph Finset Erdos159Research

example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC4 : ¬ (cycleGraph 4).IsContained G) :
    (∑ v, (G.degree v).choose 2) ≤ (Fintype.card V).choose 2 :=
  neighbor_pair_budget G ((not_cycleFour_contained_iff G).mp hC4)

example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC4 : ¬ (cycleGraph 4).IsContained G) :
    G.edgeFinset.card ^ 2 ≤ (Fintype.card V) ^ 3 :=
  edge_card_sq_le_card_cube G hC4

#print axioms Erdos159Research.neighbor_pair_families_disjoint
#print axioms Erdos159Research.neighbor_pair_budget
#print axioms Erdos159Research.nat_sq_eq_two_mul_choose_two_add
#print axioms Erdos159Research.degree_square_sum_le_twice_card_sq
#print axioms Erdos159Research.edge_card_sq_le_card_cube
