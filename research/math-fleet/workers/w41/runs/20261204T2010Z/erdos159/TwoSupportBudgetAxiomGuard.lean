import C4TwoSupportBudget

/-!
Literal signatures for the exact far two-support budget. The hypotheses on
both counted vertex families and global primary optimality are expanded.
The conclusion uses the actual representative graph edge count.
-/

open SimpleGraph Erdos159Research

example {V : Type} [Finite V] (G : SimpleGraph V) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) (p : V → V) {a b q : V}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hpa : PrivateNeighbor G I a (p a)) (hpb : PrivateNeighbor G I b (p b))
    (hq : q ∉ I ∧ G.Adj a q ∧ G.Adj b q ∧
      (∀ z ∈ I, G.Adj q z → z = a ∨ z = b) ∧ ¬ G.Adj (p b) q)
    (havoid : ¬ G.Adj (p a) q) : G.Adj (p a) (p b) :=
  far_two_support_representatives_adj G hI p ha hb hab hpa hpb hq havoid

example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc4 : CommonNeighborUnique G) {I A M : Finset V}
    (hI : G.IsMaximumIndepSet I)
    (hoptimal : ∀ K : Finset V, G.IsMaximumIndepSet K →
      (positivePrivateRoots G K).card ≤ (positivePrivateRoots G I).card)
    (p : V → V)
    (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v))
    (hA : ∀ q ∈ A, ∃ a ∈ positivePrivateRoots G I,
      ∃ b ∈ positivePrivateRoots G I, a ≠ b ∧
        (q ∉ I ∧ G.Adj a q ∧ G.Adj b q ∧
          (∀ z ∈ I, G.Adj q z → z = a ∨ z = b) ∧ ¬ G.Adj (p b) q) ∧
        ¬ G.Adj (p a) q)
    (hM : ∀ q ∈ M, ∃ v ∈ positivePrivateRoots G I, ∃ u ∈ I,
      u ∉ positivePrivateRoots G I ∧
        q ∉ I ∧ G.Adj u q ∧ G.Adj v q ∧
          (∀ z ∈ I, G.Adj q z → z = u ∨ z = v) ∧ ¬ G.Adj (p v) q) :
    2 * A.card + M.card ≤
      2 * (representativeGraph G (positivePrivateRoots G I) p).edgeFinset.card :=
  far_two_support_weighted_bound G hc4 ⟨hI, hoptimal⟩ p hp hA hM

#print axioms Erdos159Research.far_two_support_representatives_adj
#print axioms Erdos159Research.far_two_support_weighted_bound
