import MathlibWitnesses
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Erdos64.SmallWitness

open SimpleGraph

/-- A descending spanning tree gives upper distance bounds; a one-Lipschitz labelling certifies the lower bounds. -/
theorem distance_from_labels {V : Type*} (G : SimpleGraph V) (root : V) (rank : V → Nat)
    (zero : rank root = 0)
    (parent : ∀ v, v ≠ root → ∃ u, rank v = rank u+1 ∧ G.Adj u v)
    (lipschitz : ∀ u v, G.Adj u v → rank v ≤ rank u+1) :
    G.Connected ∧ ∀ v, G.dist root v = rank v := by
  have walks (n : Nat) : ∀ v, rank v = n → ∃ p : G.Walk root v, p.length = rank v := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v size
      by_cases same : v = root
      · subst v
        exact ⟨.nil, zero.symm⟩
      · obtain ⟨u, step, edge⟩ := parent v same
        obtain ⟨p, length⟩ := ih (rank u) (by omega) u rfl
        refine ⟨p.append (.cons edge .nil), ?_⟩
        simp [length,step]
  have along {u v : V} (p : G.Walk u v) : rank v ≤ rank u+p.length := by
    induction p with
    | nil => simp
    | cons e path ih =>
      have edge := lipschitz _ _ e
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have rooted (v : V) : G.Reachable root v := ⟨(walks (rank v) v rfl).choose⟩
  constructor
  · exact ⟨fun u v => (rooted u).symm.trans (rooted v), ⟨root⟩⟩
  · intro v
    obtain ⟨p, length⟩ := walks (rank v) v rfl
    obtain ⟨q, shortest⟩ := (rooted v).exists_walk_length_eq_dist
    apply le_antisymm ((SimpleGraph.dist_le p).trans_eq length)
    simpa only [zero, Nat.zero_add, shortest] using along q

private def levels19 : Fin 19 → Nat := ![1,0,2,2,1,3,3,3,3,2,2,4,5,4,4,4,3,4,3]
private def previous19 : Fin 19 → Fin 19 := ![1,1,0,0,1,2,2,3,3,4,4,5,11,18,6,16,10,18,9]

theorem witness19_marked_distance : witness19.Connected ∧ witness19.dist 1 12 = 5 := by
  have parents : ∀ v : Fin 19, v ≠ 1 → levels19 v = levels19 (previous19 v)+1 ∧ witness19.Adj (previous19 v) v := by
    decide +kernel
  have bounds : ∀ u v : Fin 19, witness19.Adj u v → levels19 v ≤ levels19 u+1 := by decide +kernel
  obtain ⟨connected, allDistances⟩ := distance_from_labels witness19 1 levels19 (by decide)
    (fun v different => ⟨previous19 v, parents v different⟩) bounds
  exact ⟨connected, (allDistances 12).trans (by decide)⟩

private def levels20 : Fin 20 → Nat := ![1,0,2,2,1,3,3,3,3,2,2,3,3,3,4,4,4,4,4,4]
private def previous20 : Fin 20 → Fin 20 := ![1,1,0,0,1,2,2,3,3,4,4,10,10,9,6,13,7,11,12,8]

theorem witness20_marked_distance : witness20.Connected ∧ witness20.dist 1 5 = 3 := by
  have parents : ∀ v : Fin 20, v ≠ 1 → levels20 v = levels20 (previous20 v)+1 ∧ witness20.Adj (previous20 v) v := by
    decide +kernel
  have bounds : ∀ u v : Fin 20, witness20.Adj u v → levels20 v ≤ levels20 u+1 := by decide +kernel
  obtain ⟨connected, allDistances⟩ := distance_from_labels witness20 1 levels20 (by decide)
    (fun v different => ⟨previous20 v, parents v different⟩) bounds
  exact ⟨connected, (allDistances 5).trans (by decide)⟩

private def levels21 : Fin 21 → Nat := ![1,0,2,2,1,3,3,3,3,2,2,3,4,4,4,4,3,4,3,4,3]
private def previous21 : Fin 21 → Fin 21 := ![1,1,0,0,1,2,2,3,3,4,4,2,6,8,16,7,9,18,9,18,10]

theorem witness21_marked_distance : witness21.Connected ∧ witness21.dist 1 5 = 3 := by
  have parents : ∀ v : Fin 21, v ≠ 1 → levels21 v = levels21 (previous21 v)+1 ∧ witness21.Adj (previous21 v) v := by
    decide +kernel
  have bounds : ∀ u v : Fin 21, witness21.Adj u v → levels21 v ≤ levels21 u+1 := by decide +kernel
  obtain ⟨connected, allDistances⟩ := distance_from_labels witness21 1 levels21 (by decide)
    (fun v different => ⟨previous21 v, parents v different⟩) bounds
  exact ⟨connected, (allDistances 5).trans (by decide)⟩

end Erdos64.SmallWitness

#print axioms Erdos64.SmallWitness.witness19_marked_distance
#print axioms Erdos64.SmallWitness.witness20_marked_distance
#print axioms Erdos64.SmallWitness.witness21_marked_distance
