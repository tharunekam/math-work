import C4PentagonDeletion

/-! Exact type checks and axiom audit for pentagon deletion and disjoint extension. -/

open Finset SimpleGraph Erdos159Research
universe u
variable {V : Type u}

example (G : SimpleGraph V) (S : Finset V) (a : ℕ)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained (G.induce (S : Set V)))
    (hα : ∀ I : Finset V, I ⊆ S → G.IsIndepSet I → I.card ≤ a) :
    S.card ≤ a * (Nat.sqrt (2*a-1) + 2) := no_pentagon_induce_finset_order_bound G S a h4 h5 hα

example [DecidableEq V] (G : SimpleGraph V) (S T : Finset V) (a : ℕ)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained (G.induce ((S \ T : Finset V) : Set V)))
    (hα : ∀ I : Finset V, I ⊆ S → G.IsIndepSet I → I.card ≤ a) :
    S.card ≤ T.card + a * (Nat.sqrt (2*a-1) + 2) :=
  pentagon_deletion_finset_order_bound G S T a h4 h5 hα

example [Fintype V] (G : SimpleGraph V) (T : Finset V)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (hhit : ∀ f : Copy (cycleGraph 5) G, ∃ i, f i ∈ T) :
    Fintype.card V ≤ T.card + G.indepNum * (Nat.sqrt (2*G.indepNum-1) + 2) :=
  pentagon_hitting_set_order_bound G T h4 hhit

example [Fintype V] (G : SimpleGraph V) (T : Finset V)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (horder : T.card + G.indepNum * (Nat.sqrt (2*G.indepNum-1) + 2) < Fintype.card V) :
    ∃ f : Copy (cycleGraph 5) G, ∀ i, f i ∉ T := exists_pentagon_avoiding_finset G T h4 horder

example [Fintype V] (G : SimpleGraph V) (k : ℕ) (F : Fin k → Copy (cycleGraph 5) G)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (horder : k*5 + G.indepNum * (Nat.sqrt (2*G.indepNum-1) + 2) < Fintype.card V) :
    ∃ f : Copy (cycleGraph 5) G, ∀ j i t, f i ≠ F j t :=
  exists_pentagon_disjoint_from_family G k F h4 horder

#print axioms Erdos159Research.no_pentagon_induce_finset_order_bound
#print axioms Erdos159Research.pentagon_deletion_finset_order_bound
#print axioms Erdos159Research.pentagon_hitting_set_order_bound
#print axioms Erdos159Research.exists_pentagon_avoiding_finset
#print axioms Erdos159Research.exists_pentagon_disjoint_from_family
