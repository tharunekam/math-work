import BridgeReduction
import DisconnectedReduction

/-!
An admissible graph with a dyadic-cycle-free induced-minimal vertex set has no
cut vertex. The two old degree exceptions can be anywhere in the graph.
-/

namespace W402.CutVertex

open SimpleGraph

private abbrev Away {V : Type} (v : V) := {x : V // x ≠ v}

private def wing {V : Type} (G : SimpleGraph V) (v : V) (r : Away v) : Set V :=
  {y | ∃ hy : y ≠ v, (G.induce {x | x ≠ v}).Reachable r ⟨y, hy⟩}

private theorem reach_neighbor {V : Type} (G : SimpleGraph V) (v : V)
    {u t : V} (path : G.Walk u t) :
    ∀ hu : u ≠ v, t = v → ∃ w : Away v, G.Adj v w.val ∧
      (G.induce {x | x ≠ v}).Reachable ⟨u, hu⟩ w := by
  induction path with
  | nil =>
    intro hu atEnd
    exact (hu atEnd).elim
  | @cons u w t edge _ ih =>
    intro hu atEnd
    by_cases atCut : w = v
    · refine ⟨⟨u, hu⟩, ?_, SimpleGraph.Reachable.refl _⟩
      simpa only [atCut] using edge.symm
    · obtain ⟨last, contact, reachable⟩ := ih atCut atEnd
      have step : (G.induce {x | x ≠ v}).Adj ⟨u, hu⟩ ⟨w, atCut⟩ := edge
      exact ⟨last, contact, step.reachable.trans reachable⟩

/-- In a connected graph, disconnecting the other vertices by deleting any
vertex exhibits a proper admissible side to the smaller-order induction. -/
theorem reduce {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (v : V) (connected : G.Connected)
    (cut : ¬ (G.induce {x | x ≠ v}).Connected) (few : M.card ≤ 2)
    (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ x ∉ M, 3 ≤ G.degree x)
    (smaller : ∀ (X : Type) [Fintype X] (K : SimpleGraph X) [DecidableRel K.Adj]
      (D : Finset X), 3 ≤ Fintype.card X → Fintype.card X < Fintype.card V →
      D.card ≤ 2 → (∀ x, 2 ≤ K.degree x) → (∀ x ∉ D, 3 ≤ K.degree x) → Dyadic K) :
    Dyadic G := by
  classical
  let H := G.induce {x | x ≠ v}
  obtain ⟨neighbor, edge, _⟩ := missing_neighbor G v [] (by
    have bound := floor v
    simp only [List.length_nil]
    omega)
  have nonempty : Nonempty (Away v) := ⟨⟨neighbor, edge.ne.symm⟩⟩
  obtain ⟨p, q, apart⟩ : ∃ p q : Away v, ¬ H.Reachable p q := by
    by_contra! all
    exact cut ⟨all, nonempty⟩
  have disjoint : Disjoint (wing G v p).toFinset (wing G v q).toFinset := by
    apply Finset.disjoint_left.mpr
    intro y left right
    obtain ⟨_, fromP⟩ := Set.mem_toFinset.mp left
    obtain ⟨_, fromQ⟩ := Set.mem_toFinset.mp right
    exact apart (fromP.trans fromQ.symm)
  have side (r other : Away v) (isolated : ¬ H.Reachable r other)
      (sparse : (M ∩ (wing G v r).toFinset).card ≤ 1) : Dyadic G := by
    have outside : v ∉ wing G v r := fun ⟨h, _⟩ => h rfl
    have missed : other.val ∉ wing G v r := fun ⟨_, h⟩ => isolated h
    have closed (x : wing G v r) (y : V) (adj : G.Adj x.val y) (notMem : y ∉ wing G v r) :
        y = v := by
      by_contra diff
      obtain ⟨hx, reaches⟩ := x.property
      have step : H.Adj ⟨x.val, hx⟩ ⟨y, diff⟩ := adj
      exact notMem ⟨diff, reaches.trans step.reachable⟩
    obtain ⟨path⟩ := connected r.val v
    obtain ⟨w, contact, reached⟩ := reach_neighbor G v path r.property rfl
    have inside : w.val ∈ wing G v r := ⟨w.property, reached⟩
    have eq : M.filter (fun x => x ∈ wing G v r) = M ∩ (wing G v r).toFinset := by
      ext x
      simp
    exact cut_side_reduce G M (wing G v r) v other.val outside missed other.property
      closed ⟨⟨w.val, inside⟩, contact⟩ (by rw [eq]; exact sparse) floor ordinary smaller
  rcases one_sparse_side M _ _ few disjoint with left | right
  · exact side p q apart left
  · exact side q p (fun road => apart road.symm) right

/-- A smallest counterexample is connected and deletion of any one vertex
preserves connectedness. -/
theorem minimal_connected {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (few : M.card ≤ 2)
    (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ x ∉ M, 3 ≤ G.degree x)
    (smaller : ∀ (X : Type) [Fintype X] (K : SimpleGraph X) [DecidableRel K.Adj]
      (D : Finset X), 3 ≤ Fintype.card X → Fintype.card X < Fintype.card V →
      D.card ≤ 2 → (∀ x, 2 ≤ K.degree x) → (∀ x ∉ D, 3 ≤ K.degree x) → Dyadic K)
    (free : ¬ Dyadic G) : G.Connected ∧ ∀ v : V, (G.induce {x | x ≠ v}).Connected := by
  have connected : G.Connected := by
    by_contra disconnected
    exact free (reduce_disconnected G M many disconnected few floor ordinary smaller)
  refine ⟨connected, ?_⟩
  intro v
  by_contra cut
  exact free (reduce G M v connected cut few floor ordinary smaller)

/-- If a side with two distinct exits contains no low vertex, its two
attachment vertices are the only new degree exceptions. -/
theorem two_exit_side {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [DecidablePred (· ∈ s)] (p q : s) (a b outside : V)
    (different : p ≠ q) (missed : outside ∉ s)
    (exits : ∀ x : s, ∀ y, G.Adj x.val y → y ∉ s →
      (x = p ∧ y = a) ∨ (x = q ∧ y = b))
    (high : ∀ x : s, 3 ≤ G.degree x.val)
    (smaller : ∀ (X : Type) [Fintype X] (K : SimpleGraph X) [DecidableRel K.Adj]
      (D : Finset X), 3 ≤ Fintype.card X → Fintype.card X < Fintype.card V →
      D.card ≤ 2 → (∀ x, 2 ≤ K.degree x) → (∀ x ∉ D, 3 ≤ K.degree x) → Dyadic K) :
    Dyadic G := by
  classical
  let K := G.induce s
  let D : Finset s := {p,q}
  have floor (x : s) : 2 ≤ K.degree x := by
    have bound : G.degree x.val ≤ K.degree x + 1 := by
      by_cases atP : x = p
      · apply loss_at_most_one G s x a
        intro y edge away
        by_contra outsideSide
        rcases exits x y edge outsideSide with left | right
        · exact away left.2
        · exact different (atP.symm.trans right.1)
      · apply loss_at_most_one G s x b
        intro y edge away
        by_contra outsideSide
        rcases exits x y edge outsideSide with left | right
        · exact atP left.1
        · exact away right.2
    have original := high x
    omega
  have ordinary (x : s) (unmarked : x ∉ D) : 3 ≤ K.degree x := by
    have closed : G.neighborSet x.val ⊆ s := by
      intro y edge
      by_contra outsideSide
      apply unmarked
      rcases exits x y edge outsideSide with left | right
      · exact Finset.mem_insert.mpr (Or.inl left.1)
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr right.1)
    have same : K.degree x = G.degree x.val := SimpleGraph.degree_induce_of_neighborSet_subset closed
    rw [same]
    exact high x
  have few : D.card ≤ 2 := by
    simpa only [D,Finset.card_singleton] using Finset.card_insert_le p ({q} : Finset s)
  have many : 3 ≤ Fintype.card s := (floor p).trans_lt (K.degree_lt_card_verts p)
  obtain ⟨k,hk,cycle⟩ := smaller s K D many (Fintype.card_subtype_lt missed) few floor ordinary
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

end W402.CutVertex

#print axioms W402.CutVertex.reduce
#print axioms W402.CutVertex.minimal_connected
#print axioms W402.CutVertex.two_exit_side
