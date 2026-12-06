import EnhancedPaired
import PlacementDeletion

namespace Erdos64BoundedCycles

open SimpleGraph

def deletionGuard (advice : ℕ → ℕ → ℕ × ℕ) (i j k : ℕ) (E : EdgeList) : Bool :=
  let code := advice i j
  if code.1 = 0 then false else if code.1 = 1 then
    W402.EdgeMinimal.highEdgeOK k E (code.2 % 32) (code.2 / 32)
  else W402.EdgeMinimal.deletionOK k E (code.1 - 2) code.2

theorem deletion_search_conclude {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (connected : G.Connected) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (deletions : ℕ → ℕ → ℕ × ℕ)
    (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness) (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => deletionGuard deletions row j k E || localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := connected.exists_path_of_dist a b
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  rcases Bool.or_eq_true_iff.mp pass with removed | pass
  · let p : W402.Placement G a b zs k E :=
      ⟨state.size,state.distinct,state.pair,state.edges_hold⟩
    let code := deletions i j
    change (if code.1 = 0 then false else if code.1 = 1 then
        W402.EdgeMinimal.highEdgeOK k E (code.2 % 32) (code.2 / 32)
      else W402.EdgeMinimal.deletionOK k E (code.1 - 2) code.2) = true at removed
    by_cases absent : code.1 = 0
    · simp only [if_pos absent,Bool.false_eq_true] at removed
    · rw [if_neg absent] at removed
      by_cases high : code.1 = 1
      · rw [if_pos high] at removed
        exact W402.EdgeMinimal.highEdgeOK_impossible G p independent removed
      · rw [if_neg high] at removed
        exact none (W402.EdgeMinimal.deletionOK_sound G p floor ordinary atA atB near independent smaller removed)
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

#print axioms deletion_search_conclude

end Erdos64BoundedCycles
