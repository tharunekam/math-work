import C4PentagonSphereCounting

/-! Signature and axiom checks for C4PentagonSphereCounting. -/

open Erdos159Research SimpleGraph Finset

namespace PentagonSphereCountingGuard

universe u
variable {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem literalNeighbors (S : Finset V) (v : V) :
    neighborsInFinset G S v = S.filter (fun x => G.Adj v x) := by
  ext x
  simp only [mem_neighborsInFinset, Finset.mem_filter]

private theorem literalSphere [DecidableEq V] (S : Finset V) (v : V) :
    secondNeighborSphere G S v =
      (S.filter (fun u => G.Adj v u)).biUnion
        (fun u => (S.filter (fun x => G.Adj u x)).erase v) := by
  ext x
  simp only [mem_secondNeighborSphere, mem_secondNeighborBranch, mem_neighborsInFinset,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]

example [DecidableEq V] (S : Finset V) (v : V) :
    (S.filter (fun u => G.Adj v u)).biUnion
      (fun u => (S.filter (fun x => G.Adj u x)).erase v) ⊆ S := by
  rw [← literalSphere G]
  exact secondNeighborSphere_subset G S v

example [DecidableEq V] (S : Finset V) (d : ℕ) (v : V) (hv : v ∈ S)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (hdegree : ∀ u ∈ S, d ≤ (S.filter (fun x => G.Adj u x)).card) :
    d * (d - 1) ≤ ((S.filter (fun u => G.Adj v u)).biUnion
      (fun u => (S.filter (fun x => G.Adj u x)).erase v)).card := by
  rw [← literalSphere G]
  apply minimum_degree_mul_pred_le_secondNeighborSphere_card G S d v hv h4
  simpa only [literalNeighbors G] using hdegree

example (S : Finset V) (d a : ℕ) (v : V) (hv : v ∈ S)
    (h3 : G.CliqueFree 3) (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained G)
    (hdegree : ∀ u ∈ S, d ≤ (S.filter (fun x => G.Adj u x)).card)
    (hα : ∀ T : Finset V, T ⊆ S → G.IsIndepSet T → T.card ≤ a) :
    d * (d - 1) ≤ a := by
  refine minimum_degree_mul_pred_le_independence_bound G S d a v hv h3 h4 h5 ?_ hα
  simpa only [literalNeighbors G] using hdegree

example (S : Finset V) (a : ℕ) (hS : S.Nonempty)
    (h3 : G.CliqueFree 3) (h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained G)
    (hα : ∀ T : Finset V, T ⊆ S → G.IsIndepSet T → T.card ≤ a) :
    ∃ v ∈ S, (S.filter (fun x => G.Adj v x)).card ≤ Nat.sqrt a + 1 := by
  simpa only [literalNeighbors G] using
    exists_low_degree_of_no_three_four_five_cycles G S a hS h3 h4 h5 hα

end PentagonSphereCountingGuard

#print axioms Erdos159Research.secondNeighborSphere_subset
#print axioms Erdos159Research.minimum_degree_mul_pred_le_secondNeighborSphere_card
#print axioms Erdos159Research.minimum_degree_mul_pred_le_independence_bound
#print axioms Erdos159Research.exists_low_degree_of_no_three_four_five_cycles
