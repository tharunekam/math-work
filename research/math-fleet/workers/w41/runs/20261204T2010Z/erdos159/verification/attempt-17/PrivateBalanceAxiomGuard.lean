import C4PrivateBalance

/-! Literal independent signatures and named axiom reports for positivity accounting. -/

open SimpleGraph Erdos159Research

example {V : Type} [DecidableEq V] (A B : Finset V) :
    B.card + (A \ B).card = A.card + (B \ A).card :=
  finset_gain_loss_identity A B

example {V : Type} [DecidableEq V] {A B : Finset V}
    (hcard : B.card ≤ A.card) : (B \ A).card ≤ (A \ B).card :=
  finset_gains_le_losses_of_card_le hcard

example {V : Type} (G : SimpleGraph V) {I : Finset V} {v : V} :
    v ∈ positivePrivateRoots G I ↔ v ∈ I ∧ ∃ x, PrivateNeighbor G I v x :=
  mem_positivePrivateRoots G

example {V : Type} (G : SimpleGraph V) (I : Finset V) :
    positivePrivateRoots G I ⊆ I := positivePrivateRoots_subset G I

example {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ I : Finset V, G.IsMaximumIndepSet I ∧
      ∀ J : Finset V, G.IsMaximumIndepSet J →
        (positivePrivateRoots G J).card ≤ (positivePrivateRoots G I).card :=
  private_optimal_maximum_exists G

example {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    {I J : Finset V} (hI : G.IsMaximumIndepSet I)
    (hoptimal : ∀ K : Finset V, G.IsMaximumIndepSet K →
      (positivePrivateRoots G K).card ≤ (positivePrivateRoots G I).card)
    (hJ : G.IsMaximumIndepSet J) :
    (positivePrivateRoots G J \ positivePrivateRoots G I).card ≤
      (positivePrivateRoots G I \ positivePrivateRoots G J).card :=
  private_optimal_gains_le_losses G ⟨hI, hoptimal⟩ hJ

example {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    {I J : Finset V} (hI : G.IsMaximumIndepSet I)
    (hoptimal : ∀ K : Finset V, G.IsMaximumIndepSet K →
      (positivePrivateRoots G K).card ≤ (positivePrivateRoots G I).card)
    (hJ : G.IsMaximumIndepSet J) {v x : V}
    (hv : v ∈ I) (hpv : ∃ q, PrivateNeighbor G I v q)
    (hx : x ∈ J) (hpx : ∃ q, PrivateNeighbor G J x q) :
    ((positivePrivateRoots G J).erase x \ (positivePrivateRoots G I).erase v).card ≤
      ((positivePrivateRoots G I).erase v \ (positivePrivateRoots G J).erase x).card :=
  private_optimal_erased_gains_le_losses G ⟨hI, hoptimal⟩ hJ
    ((mem_positivePrivateRoots G).mpr ⟨hv, hpv⟩)
    ((mem_positivePrivateRoots G).mpr ⟨hx, hpx⟩)

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {v u : V} :
    u ∈ (positivePrivateRoots G I).erase v ↔
      u ∈ I.erase v ∧ ∃ q, PrivateNeighbor G I u q :=
  mem_erased_positivePrivateRoots G

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {v x u : V} (hx : x ∉ I) :
    u ∈ (positivePrivateRoots G (insert x (I.erase v))).erase x ↔
      u ∈ I.erase v ∧ ∃ q, PrivateNeighbor G (insert x (I.erase v)) u q :=
  mem_swapped_erased_positivePrivateRoots G hx

example {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsMaximumIndepSet I)
    (hoptimal : ∀ K : Finset V, G.IsMaximumIndepSet K →
      (positivePrivateRoots G K).card ≤ (positivePrivateRoots G I).card)
    {v x : V} (hv : v ∈ I) (hx : PrivateNeighbor G I v x)
    (hJ : G.IsMaximumIndepSet (insert x (I.erase v)))
    (hreverse : PrivateNeighbor G (insert x (I.erase v)) x v) :
    ((positivePrivateRoots G (insert x (I.erase v))).erase x \
      (positivePrivateRoots G I).erase v).card ≤
      ((positivePrivateRoots G I).erase v \
        (positivePrivateRoots G (insert x (I.erase v))).erase x).card :=
  private_swap_gains_le_losses G ⟨hI, hoptimal⟩ hv hx hJ hreverse

#print axioms Erdos159Research.finset_gain_loss_identity
#print axioms Erdos159Research.finset_gains_le_losses_of_card_le
#print axioms Erdos159Research.mem_positivePrivateRoots
#print axioms Erdos159Research.positivePrivateRoots_subset
#print axioms Erdos159Research.private_optimal_maximum_exists
#print axioms Erdos159Research.private_optimal_gains_le_losses
#print axioms Erdos159Research.private_optimal_erased_gains_le_losses
#print axioms Erdos159Research.mem_erased_positivePrivateRoots
#print axioms Erdos159Research.mem_swapped_erased_positivePrivateRoots
#print axioms Erdos159Research.private_swap_gains_le_losses
