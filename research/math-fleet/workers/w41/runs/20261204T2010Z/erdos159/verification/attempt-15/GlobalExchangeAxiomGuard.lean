import C4GlobalExchange

/-! Full type guards and explicit axiom reports for the global exchange helpers. -/

open SimpleGraph Erdos159Research

universe u

example {V : Type u} (G : SimpleGraph V) (I J : Finset V) (v : V) :
    v ∈ anchorSupport G I J ↔ v ∈ I ∧ ∃ w ∈ J, G.Adj v w :=
  mem_anchorSupport G

example {V : Type u} (G : SimpleGraph V) (I J : Finset V) :
    anchorSupport G I J ⊆ I :=
  anchorSupport_subset G I J

example {V : Type u} [Finite V] (G : SimpleGraph V) {I J T : Finset V}
    (hI : G.IsMaximumIndepSet I) (hJ : G.IsIndepSet J)
    (hIJ : Disjoint I J) (hTI : T ⊆ I)
    (hsupport : ∀ v ∈ I, ∀ w ∈ J, G.Adj v w → v ∈ T) :
    J.card ≤ T.card :=
  maximum_independent_exchange_card G hI hJ hIJ hTI hsupport

example {V : Type u} [Finite V] (G : SimpleGraph V) {I J : Finset V}
    (hI : G.IsMaximumIndepSet I) (hJ : G.IsIndepSet J)
    (hIJ : Disjoint I J) : J.card ≤ (anchorSupport G I J).card :=
  maximum_independent_exchange_support G hI hJ hIJ

example {V : Type u} [Finite V] (G : SimpleGraph V) {I J T : Finset V}
    (hI : G.IsMaximumIndepSet I) (hJ : G.IsIndepSet J)
    (hIJ : Disjoint I J) (hTI : T ⊆ I)
    (hsupport : anchorSupport G I J ⊆ T) : J.card ≤ T.card :=
  maximum_independent_exchange_support_subset G hI hJ hIJ hTI hsupport

/-- Also state the conclusion with the literal filtered set, independently of its name. -/
example {V : Type u} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {I J : Finset V}
    (hI : G.IsMaximumIndepSet I) (hJ : G.IsIndepSet J)
    (hIJ : Disjoint I J) :
    J.card ≤ (I.filter (fun v => ∃ w ∈ J, G.Adj v w)).card := by
  have hfilter : anchorSupport G I J =
      I.filter (fun v => ∃ w ∈ J, G.Adj v w) := by
    ext v
    simp only [mem_anchorSupport, Finset.mem_filter]
  rw [← hfilter]
  exact maximum_independent_exchange_support G hI hJ hIJ

#print axioms Erdos159Research.anchorSupport
#print axioms Erdos159Research.mem_anchorSupport
#print axioms Erdos159Research.anchorSupport_subset
#print axioms Erdos159Research.maximum_independent_exchange_card
#print axioms Erdos159Research.maximum_independent_exchange_support
#print axioms Erdos159Research.maximum_independent_exchange_support_subset
