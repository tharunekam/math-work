import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Data.Set.Finite.Basic

/-! Missing one of many disjoint right pieces when every left vertex has finite degree. -/

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

universe u

/-- Every finite set of right neighbors misses a label from any given injective
sequence of labels. This remains true for each subsequence. -/
theorem finite_neighbors_miss_label {X Y J : Type u} (nbr : X → Finset Y)
    (label : Y → J) (seq : ℕ ↪ J) (x : X) :
    ∃ n, ∀ y ∈ nbr x, label y ≠ seq n := by
  classical
  have inf := Set.infinite_range_of_injective seq.injective
  obtain ⟨j, ⟨n, rfl⟩, outside⟩ := inf.exists_notMem_finset ((nbr x).image label)
  exact ⟨n, fun y hy eq => outside (Finset.mem_image.mpr ⟨y, hy, eq⟩)⟩

/-- At uncountable left cofinality, countably many full pairwise disjoint right
pieces suffice. There is no upper bound on the cardinality of the right side
in this one-sided finite-neighborhood statement. -/
theorem full_rectangle_of_labeled_right {X Y J : Type} (nbr : X → Finset Y)
    (label : Y → J) (seq : ℕ ↪ J)
    (full : ∀ n, #Y ≤ #(label ⁻¹' {seq n}))
    (cof : ℵ₀ < (#X).ord.cof) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ nbr x := by
  classical
  let missing (x : X) := (finite_neighbors_miss_label nbr label seq x).choose
  have avoids (x : X) : ∀ y ∈ nbr x, label y ≠ seq (missing x) :=
    (finite_neighbors_miss_label nbr label seq x).choose_spec
  have inf : ℵ₀ ≤ #X := cof.le.trans (Cardinal.cof_ord_le _)
  obtain ⟨n, big⟩ := Cardinal.infinite_pigeonhole missing inf (by simpa using cof)
  refine ⟨missing ⁻¹' {n}, label ⁻¹' {seq n}, big.ge, full n, ?_⟩
  intro x hx y hy hit
  change missing x = n at hx
  change label y = seq n at hy
  exact avoids x y hit (hy.trans (congrArg seq hx).symm)

/-- At countable left cofinality, use a right index set of uncountable
cofinality. A single cardinal bound then controls infinitely many missing
pieces if every missing piece is too small. -/
theorem full_rectangle_of_countably_bounded_left {X Y J : Type}
    (nbr : X → Finset Y) (label : Y → J) (full : ∀ j, #Y ≤ #(label ⁻¹' {j}))
    (leftLarge : ℵ₀ < #X) (indexLarge : ℵ₀ < (#J).ord.cof)
    (bounds : ℕ → Cardinal) (below : ∀ n, bounds n < #X)
    (cofinal : ∀ c < #X, ∃ n, c ≤ bounds n) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ #Y ≤ #B ∧
      ∀ x ∈ A, ∀ y ∈ B, y ∉ nbr x := by
  classical
  let A (j : J) : Set X := {x | ∀ y ∈ nbr x, label y ≠ j}
  suffices big : ∃ j, #X ≤ #(A j) by
    obtain ⟨j, size⟩ := big
    exact ⟨A j, label ⁻¹' {j}, size, full j,
      fun x hx y hy hit => hx y hit hy⟩
  by_contra no
  have small (j : J) : #(A j) < #X := lt_of_not_ge (fun h => no ⟨j, h⟩)
  let level (j : J) := (cofinal _ (small j)).choose
  have levelBound (j : J) : #(A j) ≤ bounds (level j) :=
    (cofinal _ (small j)).choose_spec
  have infJ : ℵ₀ ≤ #J := indexLarge.le.trans (Cardinal.cof_ord_le _)
  obtain ⟨m, eqJ⟩ := Cardinal.infinite_pigeonhole level infJ (by simpa using indexLarge)
  let T := level ⁻¹' ({m} : Set ℕ)
  have infT : ℵ₀ ≤ #T := by change ℵ₀ ≤ #(level ⁻¹' {m}); rwa [eqJ]
  letI : Infinite T := Cardinal.aleph0_le_mk_iff.mp infT
  let seqT := Infinite.natEmbedding T
  let seq : ℕ ↪ J := ⟨fun n => (seqT n).val, fun {_ _} h => seqT.injective (Subtype.ext h)⟩
  have sizes (n : ℕ) : #(A (seq n)) ≤ bounds m := by
    have eq : level (seq n) = m := (seqT n).property
    simpa only [eq] using levelBound (seq n)
  have cover : (Set.univ : Set X) ⊆ ⋃ n, A (seq n) := by
    intro x _
    obtain ⟨n, missing⟩ := finite_neighbors_miss_label nbr label seq x
    exact Set.mem_iUnion.mpr ⟨n, missing⟩
  let μ := max ℵ₀ (bounds m)
  have boundUnion : #(⋃ n, A (seq n)) ≤ μ := (Cardinal.mk_iUnion_le _).trans
    (Cardinal.mul_le_of_le (le_max_left _ _) (by simpa [μ] using (le_max_left ℵ₀ (bounds m)))
      (ciSup_le' fun n => (sizes n).trans (le_max_right _ _)))
  have total : #X ≤ μ := by
    simpa only [Cardinal.mk_univ] using (Cardinal.mk_le_mk_of_subset cover).trans boundUnion
  exact (max_lt leftLarge (below m)).not_ge total

end OrdinalRay

#print axioms OrdinalRay.finite_neighbors_miss_label
#print axioms OrdinalRay.full_rectangle_of_labeled_right

#print axioms OrdinalRay.full_rectangle_of_countably_bounded_left
