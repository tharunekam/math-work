import C4GirthSixOrder

/-! Signature and axiom checks for C4GirthSixOrder. -/
open SimpleGraph Finset Erdos159Research
universe u
variable {V : Type u}
example (G : SimpleGraph V) (S : Finset V) (a : ℕ)
    (h3 : G.CliqueFree 3) (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained G)
    (hα : ∀ T : Finset V, T ⊆ S → G.IsIndepSet T → T.card ≤ a) :
    S.card ≤ a * (Nat.sqrt a + 2) :=
  girth_six_finset_order_bound G S a h3 h4 h5 hα
example [Fintype V] (G : SimpleGraph V)
    (h3 : G.CliqueFree 3) (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained G) :
    (Fintype.card V)^2 ≤ 9 * G.indepNum^3 :=
  girth_six_order_sq_le_nine_cube G h3 h4 h5
#print axioms Erdos159Research.independent_subset_of_hereditary_degree
#print axioms Erdos159Research.girth_six_finset_order_bound
#print axioms Erdos159Research.square_le_nine_cube_of_sqrt_bound
#print axioms Erdos159Research.girth_six_order_sq_le_nine_cube
