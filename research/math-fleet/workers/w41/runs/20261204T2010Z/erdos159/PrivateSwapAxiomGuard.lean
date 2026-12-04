import C4PrivateSwap

/-! Independent literal signatures and axiom reports for the private-swap identities. -/

open SimpleGraph Erdos159Research

example {V : Type} [Fintype V] (G : SimpleGraph V) {I : Finset V} {v q : V} :
    q ∈ privateFinset G I v ↔ PrivateNeighbor G I v q :=
  mem_privateFinset G

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {v x : V} (hI : G.IsIndepSet I)
    (hx : PrivateNeighbor G I v x) :
    G.IsIndepSet (insert x (I.erase v) : Finset V) :=
  private_swap_isIndepSet G hI hx

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {v x : V} (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    (insert x (I.erase v)).card = I.card :=
  private_swap_card G hv hx

example {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {v x : V} (hI : G.IsMaximumIndepSet I)
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    G.IsMaximumIndepSet (insert x (I.erase v)) :=
  private_swap_isMaximumIndepSet G hI hv hx

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {v x : V} (hI : G.IsIndepSet I)
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    PrivateNeighbor G (insert x (I.erase v)) x v :=
  privateNeighbor_swap_reverse G hI hv hx

example {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {u v x q : V} (hI : G.IsIndepSet I)
    (hu : u ∈ I) (huv : u ≠ v) (hx : PrivateNeighbor G I v x) :
    PrivateNeighbor G (insert x (I.erase v)) u q ↔
      (PrivateNeighbor G I u q ∧ ¬ G.Adj x q) ∨
      (q ∉ I ∧ G.Adj u q ∧ G.Adj v q ∧
        (∀ z ∈ I, G.Adj q z → z = u ∨ z = v) ∧ ¬ G.Adj x q) :=
  privateNeighbor_swap_of_ne_iff G hI hu huv hx

example {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {v x q : V} (hI : G.IsMaximumIndepSet I)
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    PrivateNeighbor G (insert x (I.erase v)) x q ↔
      q = v ∨ (PrivateNeighbor G I v q ∧ q ≠ x) :=
  privateNeighbor_swap_root_iff G hI hv hx

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {v x : V} (hI : G.IsMaximumIndepSet I)
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    privateFinset G (insert x (I.erase v)) x =
      insert v ((privateFinset G I v).erase x) :=
  privateFinset_swap_root G hI hv hx

example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} {v x : V} (hI : G.IsMaximumIndepSet I)
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    (privateFinset G (insert x (I.erase v)) x).card =
      (privateFinset G I v).card :=
  privateFinset_swap_root_card G hI hv hx

#print axioms Erdos159Research.mem_privateFinset
#print axioms Erdos159Research.private_swap_isIndepSet
#print axioms Erdos159Research.private_swap_card
#print axioms Erdos159Research.private_swap_isMaximumIndepSet
#print axioms Erdos159Research.privateNeighbor_swap_reverse
#print axioms Erdos159Research.privateNeighbor_swap_of_ne_iff
#print axioms Erdos159Research.privateNeighbor_swap_root_iff
#print axioms Erdos159Research.privateFinset_swap_root
#print axioms Erdos159Research.privateFinset_swap_root_card
