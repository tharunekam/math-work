import C4ZeroSupportReduction

/-!
Independent literal signatures for closed-neighborhood residuals. The actual
induced-graph claims below spell out the vertex predicate rather than hiding
it behind the residual definition. No C4 or private-optimality assumption is
introduced.
-/

open SimpleGraph Erdos159Research

example {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    {I J K : Finset V} (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I)
    (hK : G.IsIndepSet K) (hJK : Disjoint J K)
    (hanti : ∀ v ∈ J, ∀ w ∈ K, ¬ G.Adj v w) :
    K.card ≤ (I \ J).card :=
  independent_anticomplete_card_le_sdiff G hI hJI hK hJK hanti

example {V : Type} [Fintype V] (G : SimpleGraph V) {J : Finset V} {v : V} :
    v ∈ zeroSupportResidual G J ↔ v ∉ J ∧ ∀ w ∈ J, ¬ G.Adj v w :=
  mem_zeroSupportResidual G

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I J : Finset V} (hI : G.IsIndepSet I) (hJI : J ⊆ I) :
    ∀ v ∈ I \ J, v ∉ J ∧ ∀ w ∈ J, ¬ G.Adj v w := by
  intro v hv
  exact (mem_zeroSupportResidual G).mp (sdiff_subset_zeroSupportResidual G hI hJI hv)

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I J K : Finset V} (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I)
    (hK : G.IsIndepSet K)
    (hKU : ∀ v ∈ K, v ∉ J ∧ ∀ w ∈ J, ¬ G.Adj v w) :
    K.card ≤ (I \ J).card :=
  zeroSupportResidual_independent_card_le G hI hJI hK
    (fun v hv => (mem_zeroSupportResidual G).mpr (hKU v hv))

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I J : Finset V} (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I) :
    ∃ S : Finset {v : V | v ∉ J ∧ ∀ w ∈ J, ¬ G.Adj v w},
      (G.induce {v : V | v ∉ J ∧ ∀ w ∈ J, ¬ G.Adj v w}).IsMaximumIndepSet S ∧
        S.card = (I \ J).card := by
  classical
  have hU : (↑(zeroSupportResidual G J) : Set V) =
      {v : V | v ∉ J ∧ ∀ w ∈ J, ¬ G.Adj v w} := by
    ext v
    simp only [zeroSupportResidual, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, Set.mem_setOf_eq, true_and]
  simpa only [hU] using zeroSupportResidual_exists_maximum G hI hJI

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I J : Finset V} (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I) :
    (G.induce {v : V | v ∉ J ∧ ∀ w ∈ J, ¬ G.Adj v w}).indepNum = (I \ J).card := by
  classical
  have hU : (↑(zeroSupportResidual G J) : Set V) =
      {v : V | v ∉ J ∧ ∀ w ∈ J, ¬ G.Adj v w} := by
    ext v
    simp only [zeroSupportResidual, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, Set.mem_setOf_eq, true_and]
  simpa only [hU] using zeroSupportResidual_indepNum G hI hJI

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I J : Finset V} {q : V} (hJI : J ⊆ I) (hq : q ∉ I) :
    (q ∉ J ∧ ∀ w ∈ J, ¬ G.Adj q w) ↔
      ∀ v ∈ I, G.Adj q v → v ∈ I \ J := by
  simpa only [mem_zeroSupportResidual] using outside_mem_zeroSupportResidual_iff G hJI hq

#print axioms Erdos159Research.independent_anticomplete_card_le_sdiff
#print axioms Erdos159Research.mem_zeroSupportResidual
#print axioms Erdos159Research.sdiff_subset_zeroSupportResidual
#print axioms Erdos159Research.zeroSupportResidual_independent_card_le
#print axioms Erdos159Research.zeroSupportResidual_exists_maximum
#print axioms Erdos159Research.zeroSupportResidual_indepNum
#print axioms Erdos159Research.outside_mem_zeroSupportResidual_iff
