import RamseyMixedGraph
import RamseyMixedDensityIdentity

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem above_eq_neighbors (v : V) :
    (Finset.univ : Finset V).bipartiteAbove G.Adj v = G.neighborFinset v := by
  ext x
  simp only [Finset.mem_bipartiteAbove,Finset.mem_univ,true_and,SimpleGraph.mem_neighborFinset]

private theorem below_eq_neighbors (v : V) :
    (Finset.univ : Finset V).bipartiteBelow G.Adj v = G.neighborFinset v := by
  ext x
  simp only [Finset.mem_bipartiteBelow,Finset.mem_univ,true_and,SimpleGraph.mem_neighborFinset]
  exact ⟨fun e => e.symm,fun e => e.symm⟩

/-- Sum the opposite-color intersections with a fixed red pole by the
middle vertex of the associated red-blue two-edge walk. -/
theorem mixed_row_sum (u : V) :
    (∑ v, mixedCount G u v) = ∑ x ∈ G.neighborFinset u, Gᶜ.degree x := by
  classical
  have col (v : V) :
      (G.neighborFinset u).bipartiteBelow Gᶜ.Adj v =
        G.neighborFinset u ∩ Gᶜ.neighborFinset v := by
    ext x
    simp only [Finset.mem_bipartiteBelow,Finset.mem_inter,SimpleGraph.mem_neighborFinset]
    exact and_congr_right (fun _ => ⟨fun e => e.symm,fun e => e.symm⟩)
  have transposed := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    Gᶜ.Adj (s := G.neighborFinset u) (t := Finset.univ)
  simp only [above_eq_neighbors,col,SimpleGraph.card_neighborFinset_eq_degree] at transposed
  exact transposed.symm

/-- Global red-blue two-edge count, summed either by its endpoints or by
its middle vertex. -/
theorem mixed_two_edge_count :
    (∑ u, ∑ v, mixedCount G u v) = ∑ x, G.degree x * Gᶜ.degree x := by
  classical
  have transposed := Finset.sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
    G.Adj (s := (Finset.univ : Finset V)) (t := Finset.univ) (fun _ x => Gᶜ.degree x)
  simpa only [mixed_row_sum,above_eq_neighbors,below_eq_neighbors,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id,SimpleGraph.card_neighborFinset_eq_degree] using transposed

/-- The exact weighted intersection formula for the actual red graph and
its simple-graph complement. -/
theorem graph_weighted_mixed_identity :
    (∑ u, ∑ v, (1+G.degree u+Gᶜ.degree v)*mixedCount G u v) =
      (∑ u, G.degree u)*(∑ v, Gᶜ.degree v) := by
  classical
  have deg (v : V) : (G.degree v : ℤ)+(Gᶜ.degree v : ℤ)=(Fintype.card V : ℤ)-1 := by
    have pos := G.degree_lt_card_verts v
    rw [SimpleGraph.degree_compl]
    omega
  have rev (u v : V) :
      (mixedCount G u v : ℤ)-(mixedCount G v u : ℤ)=(G.degree u : ℤ)-(G.degree v : ℤ) := by
    have h := mixed_reversal G u v
    omega
  have walks : (∑ u, ∑ v, (mixedCount G u v : ℤ)) =
      ∑ x, (G.degree x : ℤ)*(Gᶜ.degree x : ℤ) := by exact_mod_cast mixed_two_edge_count G
  exact_mod_cast weighted_mixed_identity (fun v => (G.degree v : ℤ))
    (fun v => (Gᶜ.degree v : ℤ)) (fun u v => (mixedCount G u v : ℤ)) deg rev walks

end Erdos77Overlap

#print axioms Erdos77Overlap.mixed_row_sum
#print axioms Erdos77Overlap.mixed_two_edge_count
#print axioms Erdos77Overlap.graph_weighted_mixed_identity
