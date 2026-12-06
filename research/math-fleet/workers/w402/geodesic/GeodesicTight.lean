import EdgeMinimal
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

namespace W402.EdgeMinimal

open SimpleGraph

private theorem quotas_after_single_deletion {V : Type*} [Fintype V] (H : SimpleGraph V)
    (quota : V → ℕ) (lower : ∀ v, quota v ≤ Nat.card (H.neighborSet v))
    {a b : V} (hab : H.Adj a b)
    (aSlack : quota a < Nat.card (H.neighborSet a))
    (bSlack : quota b < Nat.card (H.neighborSet b)) :
    ∀ v, quota v ≤ Nat.card ((H.deleteEdges {s(a,b)}).neighborSet v) := by
  classical
  let J := H.deleteEdges {s(a,b)}
  change ∀ v, quota v ≤ Nat.card (J.neighborSet v)
  have lostOne (v x : V) (edge : H.Adj v x)
      (eq : J.neighborSet v = H.neighborSet v \ {x}) :
      Nat.card (J.neighborSet v) = Nat.card (H.neighborSet v) - 1 := by
    change (J.neighborSet v).ncard = (H.neighborSet v).ncard - 1
    rw [eq, Set.ncard_sdiff_singleton_of_mem ((H.mem_neighborSet v x).mpr edge)]
  intro v
  by_cases va : v = a
  · subst v
    have left := lostOne a b hab (by ext z; simp [J, hab.ne, and_comm])
    omega
  by_cases vb : v = b
  · subst v
    have right := lostOne b a hab.symm (by ext z; simp [J, hab.ne.symm, and_comm])
    omega
  have eq : J.neighborSet v = H.neighborSet v := by
    ext z
    simp [J, va, vb]
  exact (lower v).trans_eq (by rw [eq])

/-- A quota-preserving spanning subgraph preserves the marked distance while every
edge between two vertices of degree at least four belongs to every shortest marked walk. -/
theorem all_high_edges_on_each_geodesic {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (bounded : ∀ v, quota v ≤ 3)
    (good : ∀ v, quota v ≤ Nat.card (G.neighborSet v))
    (a b : V) (reach : G.Reachable a b) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, quota v ≤ Nat.card (H.neighborSet v)) ∧
      H.Reachable a b ∧ H.dist a b = G.dist a b ∧
      ∀ x y, H.Adj x y → 4 ≤ Nat.card (H.neighborSet x) →
        4 ≤ Nat.card (H.neighborSet y) →
        ∀ p : H.Walk a b, p.length ≤ G.dist a b → s(x,y) ∈ p.edges := by
  classical
  let eligible (K : SimpleGraph V) :=
    K ≤ G ∧ (∀ v, quota v ≤ Nat.card (K.neighborSet v)) ∧
      ∃ p : K.Walk a b, p.length ≤ G.dist a b
  obtain ⟨original, length⟩ := reach.exists_walk_length_eq_dist
  obtain ⟨H, small⟩ := exists_minimalFor_of_wellFoundedLT eligible
    (fun K : SimpleGraph V => K.edgeSet.ncard) ⟨G, le_rfl, good, original, length.le⟩
  obtain ⟨sub, lower, historic, short⟩ : eligible H := small.prop
  have eqDist : H.dist a b = G.dist a b := le_antisymm ((dist_le historic).trans short)
    (Reachable.dist_anti sub historic.reachable)
  refine ⟨H, sub, lower, historic.reachable, eqDist, ?_⟩
  intro x y adjacent xHigh yHigh p within
  by_contra omitted
  let J := H.deleteEdges {s(x,y)}
  have below : J ≤ H := H.deleteEdges_le _
  have absent : ¬J.Adj x y := by simp [J]
  have strict : J < H := lt_of_le_not_ge below (fun other => absent (other adjacent))
  have keep : ∀ e, e ∈ p.edges → e ∈ J.edgeSet := by
    intro e inside
    change e ∈ (H.deleteEdges {s(x,y)}).edgeSet
    rw [edgeSet_deleteEdges]
    refine ⟨p.edges_subset_edgeSet inside, ?_⟩
    intro removed
    have same : e = s(x,y) := Set.mem_singleton_iff.mp removed
    exact omitted (same ▸ inside)
  have qx : quota x < Nat.card (H.neighborSet x) :=
    (bounded x).trans_lt ((by decide : 3 < 4).trans_le xHigh)
  have qy : quota y < Nat.card (H.neighborSet y) :=
    (bounded y).trans_lt ((by decide : 3 < 4).trans_le yHigh)
  have feasible : eligible J :=
    ⟨below.trans sub, quotas_after_single_deletion H quota lower adjacent qx qy,
      p.transfer J keep, (p.length_transfer keep).le.trans within⟩
  exact small.not_lt feasible (Set.ncard_lt_ncard (SimpleGraph.edgeSet_strict_mono strict))

#print axioms all_high_edges_on_each_geodesic

end W402.EdgeMinimal
