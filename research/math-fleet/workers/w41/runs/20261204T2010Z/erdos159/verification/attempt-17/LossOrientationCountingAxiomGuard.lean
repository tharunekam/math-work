import C4LossOrientationCounting

/-!
Literal signatures and axiom reports for actual loss-orientation counting.
The graph capacity theorem assumes independence, C4 exclusion, private
representatives, and explicit avoidance of an actual edge family. It does
not assume any bound on the number of losses or on the number of edges.
-/

open SimpleGraph Erdos159Research

example {V : Type} (G : SimpleGraph V) (I : Finset V) (v x : V) :
    privateSwapLosses G I v x ⊆ positivePrivateRoots G I :=
  privateSwapLosses_subset_positive G I v x

example {V : Type} (G : SimpleGraph V) {I : Finset V} {p : V → V}
    {ab : positivePrivateRoots G I × positivePrivateRoots G I} :
    ab ∈ privateLossOrientations G I p ↔
      (ab.2 : V) ∈ privateSwapLosses G I (ab.1 : V) (p (ab.1 : V)) :=
  mem_privateLossOrientations G

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (I : Finset V) (p : V → V) (a : positivePrivateRoots G I) :
    ((privateLossOrientations G I p).filter (fun ab => ab.1 = a)).card =
      (privateSwapLosses G I (a : V) (p (a : V))).card :=
  privateLossOrientations_fiber_card G I p a

example {V : Type} (G : SimpleGraph V) (I : Finset V) (p : V → V) :
    (privateLossOrientations G I p).card =
      ∑ v ∈ positivePrivateRoots G I, (privateSwapLosses G I v (p v)).card :=
  privateLossOrientations_card G I p

example {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc4 : CommonNeighborUnique G) {I : Finset V} (hI : G.IsIndepSet I)
    (p : V → V) (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v))
    {ab : positivePrivateRoots G I × positivePrivateRoots G I}
    (hab : ab ∈ privateLossOrientations G I p) :
    G.Adj (p (ab.1 : V)) (p (ab.2 : V)) :=
  privateLossOrientations_adj G hc4 hI p hp hab

example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc4 : CommonNeighborUnique G) {I : Finset V} (hI : G.IsIndepSet I)
    (p : V → V) (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v))
    {F : Finset (Sym2 (positivePrivateRoots G I))}
    (hF : F ⊆ (representativeGraph G (positivePrivateRoots G I) p).edgeFinset)
    (havoid : ∀ a b : positivePrivateRoots G I,
      (b : V) ∈ privateSwapLosses G I (a : V) (p (a : V)) → s(a, b) ∉ F) :
    2 * F.card +
      (∑ v ∈ positivePrivateRoots G I, (privateSwapLosses G I v (p v)).card) ≤
        2 * (representativeGraph G (positivePrivateRoots G I) p).edgeFinset.card :=
  private_loss_oriented_budget G hc4 hI p hp hF havoid

#print axioms Erdos159Research.privateSwapLosses_subset_positive
#print axioms Erdos159Research.mem_privateLossOrientations
#print axioms Erdos159Research.privateLossOrientations_fiber_card
#print axioms Erdos159Research.privateLossOrientations_card
#print axioms Erdos159Research.privateLossOrientations_adj
#print axioms Erdos159Research.private_loss_oriented_budget
