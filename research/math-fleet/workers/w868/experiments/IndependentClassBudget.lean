import W868Draft.SatProfiles
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace W868.CriticalBlocks

open SimpleGraph Finset

/-- If one vertex in an independent color class misses the center, its
neighbors must fit outside both the class and the center. -/
theorem independent_class_capacity {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) {v x : V} (outside : v ∉ S) (miss : ¬ G.Adj x v)
    (same : ∀ y ∈ S, ¬ G.Adj x y) :
    S.card + 1 + Nat.card (G.neighborSet x) ≤ Fintype.card V := by
  classical
  let N := G.neighborFinset x
  have apart : Disjoint (insert v S) N := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy hn
    have xy := (G.mem_neighborFinset x y).mp hn
    rcases Finset.mem_insert.mp hy with rfl | ys
    · exact miss xy
    · exact same y ys xy
  have h := Finset.card_le_univ (insert v S ∪ N)
  rw [Finset.card_union_of_disjoint apart, Finset.card_insert_of_notMem outside] at h
  simpa only [N, G.card_neighborFinset_eq_degree, Nat.card_eq_fintype_card,
    G.card_neighborSet_eq_degree] using h

end W868.CriticalBlocks

namespace W868.SatProfiles

/-- Apply the independent-class capacity bound to the largest color class
when some vertex in it misses the center. -/
def LastClassFits (n : ℕ) (p : Profile) : Prop :=
  let (_,_,_,s) := p.1
  let (i,j,k,l) := p.2
  l < s → s + 1 + (i+j+k+l) ≤ n

instance (n : ℕ) (p : Profile) : Decidable (LastClassFits n p) := by
  rcases p with ⟨⟨a,b,c,d⟩,i,j,k,l⟩
  unfold LastClassFits
  infer_instance

def impossibleByClass (n : ℕ) : List Profile :=
  (registry n).filter fun p => !decide (LastClassFits n p)

/-- The six normalized cases with an explicit empty cardinality clause. -/
theorem six_class_obstructions :
    impossibleByClass 11 = [((1,1,1,7),(1,1,1,1)), ((1,1,1,7),(1,1,1,2)),
      ((1,1,2,6),(1,1,1,2)), ((1,1,2,6),(1,1,2,1))] ∧
    impossibleByClass 12 = [((1,1,1,8),(1,1,1,1))] ∧
    impossibleByClass 13 = [((1,1,1,9),(1,1,1,1))] := by
  exact ⟨rfl,rfl,rfl⟩

end W868.SatProfiles

#print axioms W868.CriticalBlocks.independent_class_capacity
#print axioms W868.SatProfiles.six_class_obstructions
