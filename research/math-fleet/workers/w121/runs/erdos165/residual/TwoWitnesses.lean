import TripleCodegree
import Mathlib.Data.Finset.Prod

namespace Erdos165.Residual

variable {V : Type*} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

/-- Two witnesses of a given nonedge lose exactly its endpoints when common
neighbors are restricted to vertices extending that nonedge. -/
theorem two_witnesses_degree (symm : ∀ x y, E x y → E y x)
    (triangleFree : ∀ x y z, E x y → E y z → ¬ E x z)
    (vertices : Finset V) {u v x y : V} (hu : u ∈ vertices) (hv : v ∈ vertices)
    (ne : u ≠ v) (ux : E u x) (vx : E v x) (uy : E u y) (vy : E v y) :
    ((outside E vertices {u,v}).filter (fun w => E x w ∧ E y w)).card + 2 =
      (neighbors E vertices x ∩ neighbors E vertices y).card := by
  let F := (outside E vertices {u,v}).filter (fun w => E x w ∧ E y w)
  let P : Finset V := {u,v}
  have ep : F ∪ P = neighbors E vertices x ∩ neighbors E vertices y := by
    ext w
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hf | hp
      · obtain ⟨hr,e₁,e₂⟩ := Finset.mem_filter.mp hf
        have hw := (Finset.mem_filter.mp hr).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hw,e₁⟩, Finset.mem_filter.mpr ⟨hw,e₂⟩⟩
      · change w ∈ ({u,v} : Finset V) at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hu,symm _ _ ux⟩,
            Finset.mem_filter.mpr ⟨hu,symm _ _ uy⟩⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hv,symm _ _ vx⟩,
            Finset.mem_filter.mpr ⟨hv,symm _ _ vy⟩⟩
    · intro h
      obtain ⟨hx,hy⟩ := Finset.mem_inter.mp h
      obtain ⟨hw,ex⟩ := Finset.mem_filter.mp hx
      have ey := (Finset.mem_filter.mp hy).2
      by_cases hp : w ∈ P
      · exact Finset.mem_union_right _ hp
      apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw,hp,?_⟩,ex,ey⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact triangleFree _ _ _ ux ex
      · exact triangleFree _ _ _ vx ex
  have dis : Disjoint F P := Finset.disjoint_left.mpr
    (fun _ hf hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1 hp)
  have two : P.card = 2 := by simp [P,ne]
  rw [← ep, Finset.card_union_of_disjoint dis, two]

/-- Ordered distinct pairs of witnesses give the second factorial moment of
the triple codegree. -/
theorem ordered_second_moment (symm : ∀ x y, E x y → E y x)
    (triangleFree : ∀ x y z, E x y → E y z → ¬ E x z)
    (vertices : Finset V) {u v : V} (hu : u ∈ vertices) (hv : v ∈ vertices) (ne : u ≠ v) :
    let C := neighbors E vertices u ∩ neighbors E vertices v
    let R := outside E vertices {u,v}
    let pairs := (C ×ˢ C).filter (fun p => p.1 ≠ p.2)
    (∑ w ∈ R, (pairs.filter (fun p => E p.1 w ∧ E p.2 w)).card) =
      ∑ p ∈ pairs, ((neighbors E vertices p.1 ∩ neighbors E vertices p.2).card - 2) := by
  dsimp only
  let C := neighbors E vertices u ∩ neighbors E vertices v
  let R := outside E vertices {u,v}
  let pairs := (C ×ˢ C).filter (fun p => p.1 ≠ p.2)
  change (∑ w ∈ R, (pairs.filter (fun p => E p.1 w ∧ E p.2 w)).card) = ∑ p ∈ pairs, _
  calc
    _ = ∑ p ∈ pairs, (R.filter (fun w => E p.1 w ∧ E p.2 w)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨ux,vx⟩ := Finset.mem_inter.mp hx
      obtain ⟨uy,vy⟩ := Finset.mem_inter.mp hy
      have h := two_witnesses_degree E symm triangleFree vertices hu hv ne
        (Finset.mem_filter.mp ux).2 (Finset.mem_filter.mp vx).2
        (Finset.mem_filter.mp uy).2 (Finset.mem_filter.mp vy).2
      change (R.filter (fun w => E p.1 w ∧ E p.2 w)).card + 2 = _ at h
      omega

end Erdos165.Residual
#print axioms Erdos165.Residual.two_witnesses_degree
#print axioms Erdos165.Residual.ordered_second_moment
