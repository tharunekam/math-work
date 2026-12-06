import ForcedPropagation

namespace W402.EdgeMinimal

open SimpleGraph

inductive CapacityNode (n : ℕ) where
  | closeLeaf (leaf : CapacityLeaf n)
  | addEdge (step : ForcedEdge n) (child : ℕ)
  | chooseNeighbor (x : Fin n) (why : Fin n → Exclusion) (child : Fin n → ℕ)

/-- Decreasing fuel validates arbitrary child addresses. Every admissible
missing neighbor at a split has its own checked branch. -/
def capacityTreeOK (n bound : ℕ) (db : ℕ → CapacityNode n) : ℕ → ℕ → EdgeList → Bool
  | 0,_,_ => false
  | fuel+1,idx,E =>
    match db idx with
    | .closeLeaf leaf => leafOK n bound E leaf
    | .addEdge step child => stepOK n bound E step &&
        capacityTreeOK n bound db fuel child ((step.first.val,step.last.val)::E)
    | .chooseNeighbor x why child =>
        decide ((patternGraph n E).degree x + (bound - n) < required x.val) &&
        decide (∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
          capacityTreeOK n bound db fuel (child y) ((x.val,y.val)::E) = true)

theorem capacity_tree_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (db : ℕ → CapacityNode n) (fuel idx : ℕ) (ok : capacityTreeOK n bound db fuel idx E = true) :
    Dyadic G := by
  induction fuel generalizing idx E with
  | zero => simp only [capacityTreeOK,Bool.false_eq_true] at ok
  | succ fuel ih =>
    cases item : db idx with
    | closeLeaf leaf =>
      have term : leafOK n bound E leaf = true := by simpa only [capacityTreeOK,item] using ok
      exact propagation_sound G p floor ordinary atA atB near independent cap smaller [] leaf term
    | addEdge step child =>
      rw [capacityTreeOK,item] at ok
      obtain ⟨needed,checked⟩ := Bool.and_eq_true_iff.mp ok
      by_contra noCycle
      have extended := forced_named_placement G p step.first step.last floor ordinary atA atB near independent
        cap step.why (of_decide_eq_true needed) noCycle
      exact noCycle (ih (p := extended) (idx := child) checked)
    | chooseNeighbor x why child =>
      rw [capacityTreeOK,item] at ok
      obtain ⟨few,checked⟩ := Bool.and_eq_true_iff.mp ok
      have every : ∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
          capacityTreeOK n bound db fuel (child y) ((x.val,y.val)::E) = true := of_decide_eq_true checked
      apply exhaust_named_neighbors G p x floor ordinary atA atB near independent cap why (of_decide_eq_true few)
      intro y possible missing extended
      exact ih (p := extended) (idx := child y) (every y possible missing)

#print axioms capacity_tree_sound

end W402.EdgeMinimal
