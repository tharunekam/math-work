import NeighborExclusions

namespace W402.EdgeMinimal

open SimpleGraph

structure ForcedEdge (n : ℕ) where
  first : Fin n
  last : Fin n
  why : Fin n → Exclusion

inductive CapacityLeaf (n : ℕ) where
  | shortage (vertex : Fin n) (why : Fin n → Exclusion)
  | deletion (cutMask markMask : ℕ)
  | high (x y : Fin n)
  | ring (x y : Fin n) (path : List ℕ)

def stepOK (n bound : ℕ) (E : EdgeList) (step : ForcedEdge n) : Bool :=
  decide (((possibleNeighbors n E step.first step.why).erase step.last).card + (bound - n) < required step.first.val)

def leafOK (n bound : ℕ) (E : EdgeList) : CapacityLeaf n → Bool
  | .shortage v why => decide ((possibleNeighbors n E v why).card + (bound - n) < required v.val)
  | .deletion cut marked => deletionOK n E cut marked
  | .high x y => highEdgeOK n E x.val y.val
  | .ring x y path => closed n E x.val y.val path

def propagationOK (n bound : ℕ) (E : EdgeList) (steps : List (ForcedEdge n)) (last : CapacityLeaf n) : Bool :=
  match steps with
  | [] => leafOK n bound E last
  | first :: tail =>
    stepOK n bound E first &&
      propagationOK n bound ((first.first.val,first.last.val)::E) tail last

/-- Each forced edge holds in every cycle-free completion of the same named graph.
The final witness covers all remaining completions, including smaller ambient orders. -/
theorem propagation_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (steps : List (ForcedEdge n)) (last : CapacityLeaf n) (ok : propagationOK n bound E steps last = true) :
    Dyadic G := by
  by_contra noCycle
  induction steps generalizing E with
  | nil =>
    change leafOK n bound E last = true at ok
    cases last with
    | shortage x why =>
      exact noCycle (omitted_neighbor_forces_cycle G p x floor ordinary atA atB near independent cap why
        (of_decide_eq_true ok))
    | deletion cut marked =>
      exact noCycle (deletionOK_sound G p floor ordinary atA atB near independent smaller ok)
    | high x y => exact highEdgeOK_impossible G p independent ok
    | ring x y path => exact noCycle (closed_sound p path ok)
  | cons first tail ih =>
    obtain ⟨forced, rest⟩ := Bool.and_eq_true_iff.mp ok
    have expanded := forced_named_placement G p first.first first.last floor ordinary atA atB near independent
      cap first.why (of_decide_eq_true forced) noCycle
    exact ih expanded rest

#print axioms propagation_sound

end W402.EdgeMinimal
