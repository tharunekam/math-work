import SubfieldCenters
import SubfieldOutlierBudget

namespace Erdos132.SubfieldDenseCore

open Finset Erdos132.PlanarGram Erdos132.SubfieldCenters
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A core contained in K² plus any site outside K² satisfies an explicit
rare-distance lower bound in terms of its maximum collinear occupancy. -/
theorem dense_core_budget (A B : Finset Plane) (K : Subfield ℝ) (p : Plane) (hp : p ∈ A)
    (sub : B ⊆ A) (coords : ∀ x ∈ B, x 0∈K ∧ x 1∈K)
    (outside : ¬(p 0∈K ∧ p 1∈K)) (cap : ℕ)
    (collinear_cap : ∀ S : Finset Plane, S ⊆ B →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, orient a b c=0) → S.card≤cap) :
    (A.card+1-2*(A \ B).card)*(B.card-cap-2*(rareDistances A).card) ≤
      (A \ B).card*((A \ B).card-1) := by
  classical
  let S := B.filter (fun z => sqDist p z∈K)
  let E := B.filter (fun z => sqDist p z∉K)
  have small : S.card≤cap := by
    apply collinear_cap S (filter_subset _ _)
    intro a ha b hb c hc
    by_contra h
    exact outside (center_mem_of_differences K p a b c
      (coords a (mem_filter.mp ha).1) (coords b (mem_filter.mp hb).1)
      (coords c (mem_filter.mp hc).1)
      (K.sub_mem (mem_filter.mp ha).2 (mem_filter.mp hb).2)
      (K.sub_mem (mem_filter.mp ha).2 (mem_filter.mp hc).2) h)
  have eq : S.card+E.card=B.card :=
    card_filter_add_card_filter_not (s := B) (fun z => sqDist p z∈K)
  have internal (x : Plane) (hx : x ∈ B) (y : Plane) (hy : y ∈ B) : sqDist x y∈K := by
    rw [sqDist_coords]
    exact K.add_mem (K.pow_mem (K.sub_mem (coords x hx).1 (coords y hy).1) 2)
      (K.pow_mem (K.sub_mem (coords x hx).2 (coords y hy).2) 2)
  have lower : B.card-cap-2*(rareDistances A).card≤E.card-2*(rareDistances A).card := by omega
  exact (Nat.mul_le_mul_left _ lower).trans
    (SubfieldOutlierBudget.pin_budget A B K p hp sub internal)

end Erdos132.SubfieldDenseCore

#print axioms Erdos132.SubfieldDenseCore.dense_core_budget
