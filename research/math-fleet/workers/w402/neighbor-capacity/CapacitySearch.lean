import CompactPropagation
import EnhancedPaired

namespace Erdos64BoundedCycles

open SimpleGraph

/-- Each pair of five-bit labels adds one forced edge. -/
def capacityCommands : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k+1, bits => (bits%32,(bits/32)%32)::capacityCommands k (bits/1024)

def capacityGuard (program : ℕ → ℕ → ℕ) (bound i j k : ℕ) (E : EdgeList) : Bool :=
  let entry := program i j
  if entry = 0 then false else
    let raw := entry-1
    let tag := raw%4
    let data := raw/4
    if tag = 0 then W402.EdgeMinimal.highEdgeOK k E (data%32) ((data/32)%32)
    else if tag = 1 then W402.EdgeMinimal.deletionOK k E (data%2097152) ((data/2097152)%2097152)
    else
      let count := data%8
      let commands := capacityCommands count (data/8)
      let terminal := (data/8)/(1024^count)
      let leaf := if tag = 2 then W402.EdgeMinimal.CompactLeaf.shortage (terminal%32)
        else W402.EdgeMinimal.CompactLeaf.deleteVertices (terminal%2097152) ((terminal/2097152)%2097152)
      W402.EdgeMinimal.compactOK k bound E commands leaf

theorem capacityGuard_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k bound i j : ℕ} {E : EdgeList} (p : Placement G a b xs k E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (program : ℕ → ℕ → ℕ) (ok : capacityGuard program bound i j k E = true) : Dyadic G := by
  let q : W402.Placement G a b xs k E :=
    ⟨p.size,p.distinct,p.pair,p.edges_hold⟩
  by_cases empty : program i j = 0
  · simp [capacityGuard, empty] at ok
  · let raw := program i j - 1
    let tag := raw%4
    let data := raw/4
    let count := data%8
    let terminal := (data/8)/(1024^count)
    let leaf := if tag = 2 then W402.EdgeMinimal.CompactLeaf.shortage (terminal%32)
      else W402.EdgeMinimal.CompactLeaf.deleteVertices (terminal%2097152) ((terminal/2097152)%2097152)
    unfold capacityGuard at ok
    rw [if_neg empty] at ok
    change (if tag = 0 then W402.EdgeMinimal.highEdgeOK k E (data%32) ((data/32)%32)
      else if tag = 1 then W402.EdgeMinimal.deletionOK k E (data%2097152) ((data/2097152)%2097152)
      else W402.EdgeMinimal.compactOK k bound E (capacityCommands count (data/8)) leaf) = true at ok
    by_cases high : tag = 0
    · rw [if_pos high] at ok
      exact False.elim (W402.EdgeMinimal.highEdgeOK_impossible G q independent ok)
    · rw [if_neg high] at ok
      by_cases deletion : tag = 1
      · rw [if_pos deletion] at ok
        exact W402.EdgeMinimal.deletionOK_sound G q floor ordinary atA atB near independent smaller ok
      · rw [if_neg deletion] at ok
        exact W402.EdgeMinimal.compact_sound G q floor ordinary atA atB near independent cap smaller _ _ ok

theorem capacity_search_conclude {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (connected : G.Connected) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (program : ℕ → ℕ → ℕ)
    (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness) (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => capacityGuard program bound row j k E || localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := connected.exists_path_of_dist a b
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  rcases Bool.or_eq_true_iff.mp pass with removed | pass
  · exact none (capacityGuard_sound G state floor ordinary atA atB near independent cap smaller program removed)
  · cases thing : advice i j with
    | full m c u v w z =>
      rw [thing] at pass
      exact full_neighbor_impossible G state near pass
    | ordinary w =>
      rw [thing] at pass
      cases w with
      | none => simp [localOK,metricOK] at pass
      | route route => exact route_guard_sound state distance.ge route pass
      | crowd m u v w => exact crowded_mark_impossible G state atA atB pass


#print axioms capacityGuard_sound
#print axioms capacity_search_conclude

end Erdos64BoundedCycles
