import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import OneStep

namespace Erdos165.Residual

variable {V : Type*} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

/-- A neighbor of a common neighbor of u and v either equals one of u,v
or extends the independent pair. -/
theorem common_neighbor_degree (symm : ∀ x y, E x y → E y x)
    (triangleFree : ∀ x y z, E x y → E y z → ¬ E x z)
    (vertices : Finset V) {u v z : V} (hu : u ∈ vertices) (hv : v ∈ vertices)
    (ne : u ≠ v) (uz : E u z) (vz : E v z) :
    ((outside E vertices {u,v}).filter (E z)).card + 2 = (neighbors E vertices z).card := by
  let F := (outside E vertices {u,v}).filter (E z)
  let P : Finset V := {u,v}
  have huP : u ∈ P := Finset.mem_insert_self _ _
  have hvP : v ∈ P := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have eq : F ∪ P = neighbors E vertices z := by
    ext y
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hf | hp
      · obtain ⟨hr, edge⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,edge⟩
      · change y ∈ ({u,v} : Finset V) at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hu,symm _ _ uz⟩
        · exact Finset.mem_filter.mpr ⟨hv,symm _ _ vz⟩
    · intro h
      obtain ⟨hy,edge⟩ := Finset.mem_filter.mp h
      by_cases hp : y ∈ P
      · exact Finset.mem_union_right _ hp
      apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨hy,hp,?_⟩,edge⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact triangleFree _ _ _ uz edge
      · exact triangleFree _ _ _ vz edge
  have dis : Disjoint F P := by
    apply Finset.disjoint_left.mpr
    intro y hf hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1 hp
  have two : P.card = 2 := by simp [P, ne]
  rw [← eq, Finset.card_union_of_disjoint dis, two]

/-- Count common neighbors of independent triple extensions by the witness
vertex. Each witness of the starting pair supplies all but two of its neighbors. -/
theorem triple_codegree_sum (symm : ∀ x y, E x y → E y x)
    (triangleFree : ∀ x y z, E x y → E y z → ¬ E x z)
    (vertices : Finset V) {u v : V} (hu : u ∈ vertices) (hv : v ∈ vertices) (ne : u ≠ v) :
    let C := neighbors E vertices u ∩ neighbors E vertices v
    let R := outside E vertices {u,v}
    (∑ w ∈ R, (C.filter (fun z => E z w)).card) =
      ∑ z ∈ C, ((neighbors E vertices z).card - 2) := by
  dsimp only
  let C := neighbors E vertices u ∩ neighbors E vertices v
  let R := outside E vertices {u,v}
  change (∑ w ∈ R, (C.filter (fun z => E z w)).card) = ∑ z ∈ C, _
  calc
    _ = ∑ z ∈ C, (R.filter (E z)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨uz,vz⟩ := Finset.mem_inter.mp hz
      have h := common_neighbor_degree E symm triangleFree vertices hu hv ne
        (Finset.mem_filter.mp uz).2 (Finset.mem_filter.mp vz).2
      change (R.filter (E z)).card + 2 = _ at h
      omega

end Erdos165.Residual

#print axioms Erdos165.Residual.common_neighbor_degree
#print axioms Erdos165.Residual.triple_codegree_sum
