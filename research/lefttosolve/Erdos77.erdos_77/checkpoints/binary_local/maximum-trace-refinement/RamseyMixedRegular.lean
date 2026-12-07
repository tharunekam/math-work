import RamseyMixedGraph
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem common_card_eq (u v : V) :
    Fintype.card (G.commonNeighbors u v) = (G.neighborFinset u ∩ G.neighborFinset v).card := by
  simp only [← Set.toFinset_card,SimpleGraph.commonNeighbors,Set.toFinset_inter,
    ← SimpleGraph.neighborFinset_def]

/-- If every off-diagonal mixed intersection is the same, all vertices
have the same red degree by pole reversal. The edge and non-edge common
neighbor parameters then differ by exactly one before truncated
subtraction. This includes biased examples such as the Petersen graph. -/
theorem strongly_regular_of_uniform_mixed (D : ℕ) (pole : V)
    (uniform : ∀ u v : V, u ≠ v → mixedCount G u v = D) :
    G.IsSRGWith (Fintype.card V) (G.degree pole) (G.degree pole-D-1) (G.degree pole-D) := by
  classical
  have reg (u : V) : G.degree u = G.degree pole := by
    rcases eq_or_ne u pole with rfl | ne
    · rfl
    · have rev := mixed_reversal G u pole
      rw [uniform u pole ne,uniform pole u ne.symm] at rev
      omega
  refine ⟨rfl,reg,?_,?_⟩
  · intro u v edge
    have count := mixed_partition G u v
    rw [uniform u v edge.ne,if_pos edge,reg u] at count
    rw [common_card_eq]
    omega
  · intro u v ne noEdge
    have count := mixed_partition G u v
    rw [uniform u v ne,if_neg noEdge,reg u] at count
    rw [common_card_eq]
    omega

/-- Conversely, the indicated strongly regular parameters force the
constant off-diagonal mixed count, provided d>D. -/
theorem uniform_mixed_of_strongly_regular (d D : ℕ) (smaller : D<d)
    (srg : G.IsSRGWith (Fintype.card V) d (d-D-1) (d-D))
    (u v : V) (ne : u ≠ v) : mixedCount G u v = D := by
  classical
  have count := mixed_partition G u v
  rw [←common_card_eq,srg.regular.degree_eq u] at count
  by_cases edge : G.Adj u v
  · rw [if_pos edge,srg.of_adj u v edge] at count
    omega
  · rw [if_neg edge,srg.of_not_adj u v ne edge] at count
    omega

end Erdos77Overlap

#print axioms Erdos77Overlap.strongly_regular_of_uniform_mixed
#print axioms Erdos77Overlap.uniform_mixed_of_strongly_regular
