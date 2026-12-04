import C4MixedGainCounting

/-!
Literal independent signatures for the mixed-support counting bounds.
The replacement condition on every counted vertex and the global primary
optimality assumption are expanded explicitly.
-/

open SimpleGraph Erdos159Research
open scoped BigOperators

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc4 : CommonNeighborUnique G) {I Q : Finset V}
    (hI : G.IsIndepSet I) (p : V → V)
    (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v))
    (hQ : ∀ q ∈ Q, ∃ v ∈ positivePrivateRoots G I, ∃ u ∈ I,
      u ∉ positivePrivateRoots G I ∧
        q ∉ I ∧ G.Adj u q ∧ G.Adj v q ∧
          (∀ z ∈ I, G.Adj q z → z = u ∨ z = v) ∧ ¬ G.Adj (p v) q) :
    Q.card ≤ ∑ v ∈ positivePrivateRoots G I,
      (privateSwapGains G I v (p v)).card :=
  mixed_replacement_card_le_gains G hc4 hI p hp hQ

example {V : Type} [Finite V] (G : SimpleGraph V) {I : Finset V}
    (hI : G.IsMaximumIndepSet I)
    (hoptimal : ∀ K : Finset V, G.IsMaximumIndepSet K →
      (positivePrivateRoots G K).card ≤ (positivePrivateRoots G I).card)
    (p : V → V)
    (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v)) :
    (∑ v ∈ positivePrivateRoots G I, (privateSwapGains G I v (p v)).card) ≤
      ∑ v ∈ positivePrivateRoots G I, (privateSwapLosses G I v (p v)).card :=
  privateSwapGains_sum_le_losses G ⟨hI, hoptimal⟩ p hp

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc4 : CommonNeighborUnique G) {I Q : Finset V}
    (hI : G.IsMaximumIndepSet I)
    (hoptimal : ∀ K : Finset V, G.IsMaximumIndepSet K →
      (positivePrivateRoots G K).card ≤ (positivePrivateRoots G I).card)
    (p : V → V)
    (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v))
    (hQ : ∀ q ∈ Q, ∃ v ∈ positivePrivateRoots G I, ∃ u ∈ I,
      u ∉ positivePrivateRoots G I ∧
        q ∉ I ∧ G.Adj u q ∧ G.Adj v q ∧
          (∀ z ∈ I, G.Adj q z → z = u ∨ z = v) ∧ ¬ G.Adj (p v) q) :
    Q.card ≤ ∑ v ∈ positivePrivateRoots G I,
      (privateSwapLosses G I v (p v)).card :=
  mixed_replacement_card_le_losses G hc4 ⟨hI, hoptimal⟩ p hp hQ

#print axioms Erdos159Research.mixed_replacement_card_le_gains
#print axioms Erdos159Research.privateSwapGains_sum_le_losses
#print axioms Erdos159Research.mixed_replacement_card_le_losses
