import C4PrivateLoss

/-!
Independent literal signatures for actual private-swap gains and losses.
The primary optimality hypothesis and the replacement predicate are expanded
below. In particular, absence of a simultaneous replacement remains part of
both loss criteria. No maximum-set hypothesis is added to those criteria.
-/

open SimpleGraph Erdos159Research

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {v x u : V} (hx : x ∉ I) :
    u ∈ privateSwapGains G I v x ↔
      u ∈ I.erase v ∧ ¬ (∃ q, PrivateNeighbor G I u q) ∧
        ∃ q, PrivateNeighbor G (insert x (I.erase v)) u q :=
  mem_privateSwapGains G hx

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {v x u : V} (hx : x ∉ I) :
    u ∈ privateSwapLosses G I v x ↔
      u ∈ I.erase v ∧ (∃ q, PrivateNeighbor G I u q) ∧
        ¬ (∃ q, PrivateNeighbor G (insert x (I.erase v)) u q) :=
  mem_privateSwapLosses G hx

example {V : Type} [Finite V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsMaximumIndepSet I)
    (hoptimal : ∀ K : Finset V, G.IsMaximumIndepSet K →
      (positivePrivateRoots G K).card ≤ (positivePrivateRoots G I).card)
    {v x : V} (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    (privateSwapGains G I v x).card ≤ (privateSwapLosses G I v x).card :=
  privateSwapGains_card_le_losses G ⟨hI, hoptimal⟩ hv hx

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {u v x : V} (hI : G.IsIndepSet I)
    (hu : u ∈ I) (huv : u ≠ v) (hx : PrivateNeighbor G I v x) :
    (∃ q, PrivateNeighbor G (insert x (I.erase v)) u q) ↔
      (∃ q, PrivateNeighbor G I u q ∧ ¬ G.Adj x q) ∨
        ∃ q, q ∉ I ∧ G.Adj u q ∧ G.Adj v q ∧
          (∀ z ∈ I, G.Adj q z → z = u ∨ z = v) ∧ ¬ G.Adj x q :=
  private_swap_positive_iff G hI hu huv hx

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {u v x : V} (hI : G.IsIndepSet I)
    (hu : u ∈ I) (huv : u ≠ v) (hx : PrivateNeighbor G I v x)
    (hzero : ¬ ∃ q, PrivateNeighbor G I u q) :
    u ∈ privateSwapGains G I v x ↔
      ∃ q, q ∉ I ∧ G.Adj u q ∧ G.Adj v q ∧
        (∀ z ∈ I, G.Adj q z → z = u ∨ z = v) ∧ ¬ G.Adj x q :=
  private_swap_gain_replacement_iff G hI hu huv hx hzero

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hc4 : CommonNeighborUnique G) {I : Finset V} {u v x : V}
    (hI : G.IsIndepSet I) (hu : u ∈ I) (huv : u ≠ v)
    (hx : PrivateNeighbor G I v x) :
    ((∃ q, PrivateNeighbor G I u q) ∧
      ¬ (∃ q, PrivateNeighbor G (insert x (I.erase v)) u q)) ↔
      ∃ p, privateFinset G I u = {p} ∧ G.Adj x p ∧
        ¬ (∃ q, q ∉ I ∧ G.Adj u q ∧ G.Adj v q ∧
          (∀ z ∈ I, G.Adj q z → z = u ∨ z = v) ∧ ¬ G.Adj x q) :=
  private_swap_lost_fiber_iff G hc4 hI hu huv hx

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hc4 : CommonNeighborUnique G) {I : Finset V} {u v x : V}
    (hI : G.IsIndepSet I) (hx : PrivateNeighbor G I v x) :
    u ∈ privateSwapLosses G I v x ↔
      u ∈ I.erase v ∧ ∃ p, privateFinset G I u = {p} ∧ G.Adj x p ∧
        ¬ (∃ q, q ∉ I ∧ G.Adj u q ∧ G.Adj v q ∧
          (∀ z ∈ I, G.Adj q z → z = u ∨ z = v) ∧ ¬ G.Adj x q) :=
  private_swap_loss_iff G hc4 hI hx

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {u v x q : V} (hI : G.IsIndepSet I)
    (hu : u ∈ I) (huv : u ≠ v) (hx : PrivateNeighbor G I v x)
    (hqI : q ∉ I) (huq : G.Adj u q) (hvq : G.Adj v q)
    (hsupport : ∀ z ∈ I, G.Adj q z → z = u ∨ z = v)
    (hxq : ¬ G.Adj x q) : u ∉ privateSwapLosses G I v x :=
  swapReplacement_not_mem_losses G hI hu huv hx ⟨hqI, huq, hvq, hsupport, hxq⟩

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {u v x y q : V} (hI : G.IsIndepSet I)
    (hu : u ∈ I) (hv : v ∈ I) (huv : u ≠ v)
    (hx : PrivateNeighbor G I u x) (hy : PrivateNeighbor G I v y)
    (hqI : q ∉ I) (huq : G.Adj u q) (hvq : G.Adj v q)
    (hsupport : ∀ z ∈ I, G.Adj q z → z = u ∨ z = v)
    (hxq : ¬ G.Adj x q) (hyq : ¬ G.Adj y q) :
    v ∉ privateSwapLosses G I u x ∧ u ∉ privateSwapLosses G I v y :=
  two_support_excludes_both_losses G hI hu hv huv hx hy hqI huq hvq hsupport hxq hyq

#print axioms Erdos159Research.mem_privateSwapGains
#print axioms Erdos159Research.mem_privateSwapLosses
#print axioms Erdos159Research.privateSwapGains_card_le_losses
#print axioms Erdos159Research.private_swap_positive_iff
#print axioms Erdos159Research.private_swap_gain_replacement_iff
#print axioms Erdos159Research.private_swap_lost_fiber_iff
#print axioms Erdos159Research.private_swap_loss_iff
#print axioms Erdos159Research.swapReplacement_not_mem_losses
#print axioms Erdos159Research.two_support_excludes_both_losses
