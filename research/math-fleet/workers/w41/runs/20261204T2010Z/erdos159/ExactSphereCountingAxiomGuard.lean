import C4ExactSphereCounting

/-! Independent literal finite-set signatures and dependency reports for exact sphere counting. -/

open Erdos159Research SimpleGraph Finset

namespace ExactSphereCountingGuard

universe u
variable {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem literalNeighbors (S : Finset V) (v : V) :
    neighborsInFinset G S v = S.filter (fun x => G.Adj v x) := by
  ext x
  simp only [mem_neighborsInFinset, Finset.mem_filter]

private theorem literalFull [DecidableEq V] (S : Finset V) (v : V) :
    secondNeighborSphere G S v = (S.filter (fun u => G.Adj v u)).biUnion
      (fun u => (S.filter (fun x => G.Adj u x)).erase v) := by
  ext x
  simp only [mem_secondNeighborSphere, mem_secondNeighborBranch, mem_neighborsInFinset,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]

private theorem literalExact [DecidableEq V] (S : Finset V) (v : V) :
    exactSecondNeighborSphere G S v =
      ((S.filter (fun u => G.Adj v u)).biUnion
        (fun u => (S.filter (fun x => G.Adj u x)).erase v)).filter (fun x => ¬ G.Adj v x) := by
  ext x
  simp only [mem_exactSecondNeighborSphere, mem_secondNeighborSphere, mem_secondNeighborBranch,
    mem_neighborsInFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]

example [DecidableEq V] (S : Finset V) (v : V) :
    ((S.filter (fun u => G.Adj v u)).biUnion
      (fun u => (S.filter (fun x => G.Adj u x)).erase v)).card ≤
    (((S.filter (fun u => G.Adj v u)).biUnion
      (fun u => (S.filter (fun x => G.Adj u x)).erase v)).filter (fun x => ¬ G.Adj v x)).card +
        (S.filter (fun x => G.Adj v x)).card := by
  simpa only [literalFull G, literalExact G, literalNeighbors G] using
    secondNeighborSphere_card_le_exact_add_neighbors G S v

example [DecidableEq V] (S : Finset V) (d : ℕ) (v : V) (hv : v ∈ S)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (hdeg : ∀ u ∈ S.filter (fun x => G.Adj v x),
      d ≤ (S.filter (fun x => G.Adj u x)).card) :
    (S.filter (fun x => G.Adj v x)).card * (d - 2) ≤
      (((S.filter (fun u => G.Adj v u)).biUnion
        (fun u => (S.filter (fun x => G.Adj u x)).erase v)).filter (fun x => ¬ G.Adj v x)).card := by
  rw [← literalExact G, ← literalNeighbors G]
  apply neighbor_card_mul_sub_two_le_exactSecondNeighborSphere_card G S d v hv h4
  simpa only [literalNeighbors G] using hdeg

example [DecidableEq V] (S : Finset V) (d : ℕ) (v : V) (hv : v ∈ S)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (hdeg : ∀ u ∈ S, d ≤ (S.filter (fun x => G.Adj u x)).card) :
    d * (d - 2) ≤ (((S.filter (fun u => G.Adj v u)).biUnion
      (fun u => (S.filter (fun x => G.Adj u x)).erase v)).filter (fun x => ¬ G.Adj v x)).card := by
  rw [← literalExact G]
  apply minimum_degree_mul_sub_two_le_exactSecondNeighborSphere_card G S d v hv h4
  simpa only [literalNeighbors G] using hdeg

end ExactSphereCountingGuard

#print axioms Erdos159Research.secondNeighborSphere_card_le_exact_add_neighbors
#print axioms Erdos159Research.neighbor_card_mul_sub_two_le_exactSecondNeighborSphere_card
#print axioms Erdos159Research.minimum_degree_mul_sub_two_le_exactSecondNeighborSphere_card
