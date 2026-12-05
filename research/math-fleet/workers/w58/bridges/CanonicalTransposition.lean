import Transposition
import OMAReductions.R_Erdos86_erdos_86_R2

/-!
# Coordinate-symmetric subgraphs of the upstream hypercube

This file translates the directed-incidence bound into the canonical edge count.
-/

open scoped BigOperators Classical SimpleGraph
open SimpleGraph

namespace MathFleet.W58.Transposition

variable {n : ℕ}

theorem noSquare_of_free (H : SimpleGraph (Cube n)) (hfree : ¬ cycleGraph 4 ⊑ H) :
    NoSquare H := by
  intro v i j hij
  rintro ⟨a, b, c, d⟩
  apply OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free H hfree v hij
  refine ⟨a, c, ?_, b.symm⟩
  change H.Adj (flip (flip v i) j) (flip v j)
  rw [flips_commute v hij]
  exact d.symm

theorem total_eq_twice_edges (H : SimpleGraph (Cube n)) (hH : H ≤ hypercube n) :
    (∑ i : Fin n, dirTotal H i) = 2 * H.edgeSet.ncard := by
  classical
  simpa only [dirTotal, bit, edgeAt, flip] using
    OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree H hH

theorem canonical_exchange_half (H : SimpleGraph (Cube n)) (hH : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) (σ : Equiv.Perm (Fin n)) (hne : ∀ i, i ≠ σ i)
    (hs : ∀ i x y, H.Adj x y ↔ H.Adj (exchange i (σ i) x) (exchange i (σ i) y)) :
    4 * H.edgeSet.ncard ≤ n * 2 ^ n := by
  have bound := exchange_invariant_half H (noSquare_of_free H hfree) σ hne hs
  rw [total_eq_twice_edges H hH] at bound
  omega

end MathFleet.W58.Transposition

#print axioms MathFleet.W58.Transposition.canonical_exchange_half
