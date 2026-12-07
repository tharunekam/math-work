import RamseyMixedGraph

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def adjacentIndicator (u v : V) : ℕ := if G.Adj u v then 1 else 0

/-- Number of neighbors of a vertex in a specified set. -/
def internalDegree (S : Finset V) (x : V) : ℕ := (G.neighborFinset x ∩ S).card

theorem internal_degree_sum (S : Finset V) (x : V) :
    internalDegree G S x = ∑ u∈S,adjacentIndicator G u x := by
  classical
  have sets : G.neighborFinset x ∩ S = S.filter (fun u => G.Adj u x) := by
    ext u
    simp only [Finset.mem_inter,Finset.mem_filter,SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
  change (G.neighborFinset x ∩ S).card=_
  rw [sets]
  exact Finset.card_filter _ _

private theorem red_degree_sum (u : V) :
    G.degree u=∑ x,adjacentIndicator G u x := by
  classical
  have sets : G.neighborFinset u = Finset.univ.filter (fun x => G.Adj u x) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.mem_neighborFinset]
  rw [←SimpleGraph.card_neighborFinset_eq_degree,sets]
  exact Finset.card_filter _ _

private theorem red_common_sum (u v : V) :
    (G.neighborFinset u ∩ G.neighborFinset v).card =
      ∑ x,adjacentIndicator G u x * adjacentIndicator G v x := by
  classical
  have sets : G.neighborFinset u ∩ G.neighborFinset v =
      Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj v x) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,SimpleGraph.mem_neighborFinset]
  rw [sets,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ru : G.Adj u x <;> by_cases rv : G.Adj v x <;>
    simp [adjacentIndicator,ru,rv]

/-- The first moment of the internal degree over all vertices. -/
theorem internal_first_moment (S : Finset V) :
    (∑ x,internalDegree G S x) = ∑ u∈S,G.degree u := by
  classical
  simp_rw [internal_degree_sum,red_degree_sum]
  exact Finset.sum_comm

/-- The second moment is the sum, over ordered pairs in S, of the number
of their common red neighbors. Diagonal pairs contribute degrees. -/
theorem internal_second_moment (S : Finset V) :
    (∑ x,internalDegree G S x * internalDegree G S x) =
      ∑ u∈S,∑ v∈S,(G.neighborFinset u ∩ G.neighborFinset v).card := by
  classical
  simp only [internal_degree_sum,Finset.sum_mul,Finset.mul_sum,red_common_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_comm

/-- For an arbitrary red graph, its cut, its induced red edge count, and
the principal block of the mixed-count matrix sum exactly to the size of
S times the sum of the red degrees on S. -/
theorem internal_moment_identity (S : Finset V) :
    (∑ x,internalDegree G S x * internalDegree G S x) +
      (∑ u∈S,internalDegree G S u) + (∑ u∈S,∑ v∈S,mixedCount G u v) =
      S.card*(∑ u∈S,G.degree u) := by
  classical
  have edges : (∑ u∈S,internalDegree G S u) = ∑ u∈S,∑ v∈S,adjacentIndicator G u v := by
    simp_rw [internal_degree_sum]
    exact Finset.sum_comm
  have localCount (u v : V) : (G.neighborFinset u ∩ G.neighborFinset v).card+
      adjacentIndicator G u v+mixedCount G u v=G.degree u := by
    have h := mixed_partition G u v
    change _+(if G.Adj u v then 1 else 0)+_=_
    omega
  rw [internal_second_moment,edges]
  calc
    _ = ∑ u∈S,∑ v∈S,((G.neighborFinset u ∩ G.neighborFinset v).card+
        adjacentIndicator G u v+mixedCount G u v) := by simp only [Finset.sum_add_distrib]
    _ = ∑ u∈S,S.card*G.degree u := by
      simp only [localCount,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    _ = _ := (Finset.mul_sum _ _ _).symm

end Erdos77Overlap

#print axioms Erdos77Overlap.internal_degree_sum
#print axioms Erdos77Overlap.internal_first_moment
#print axioms Erdos77Overlap.internal_second_moment
#print axioms Erdos77Overlap.internal_moment_identity
