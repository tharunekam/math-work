import C4NoFourFiveOrder

/-! Exact signatures and axiom reports for the two-cycle exclusion. -/

open SimpleGraph Finset Erdos159Research
universe u
variable {V : Type u}

example (G : SimpleGraph V) (S : Finset V) (a : ℕ)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h5 : ¬ (cycleGraph 5).IsContained G)
    (hα : ∀ T : Finset V, T ⊆ S → G.IsIndepSet T → T.card ≤ a) :
    S.card ≤ a * (Nat.sqrt (2*a-1) + 2) :=
  no_four_five_finset_order_bound G S a h4 h5 hα

example [Fintype V] (G : SimpleGraph V)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h5 : ¬ (cycleGraph 5).IsContained G) :
    (Fintype.card V)^2 ≤ 16 * G.indepNum^3 :=
  no_four_five_order_sq_le_sixteen_cube G h4 h5

#print axioms Erdos159Research.min_degree_sub_two_le_twice_alpha_pred
#print axioms Erdos159Research.no_four_five_finset_order_bound
#print axioms Erdos159Research.no_four_five_order_sq_le_sixteen_cube
