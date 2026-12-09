import FiniteRayColumns
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.FinCases

/-! In a ray-free graph, countably many left representatives and right vertices
give an infinite empty rectangle. Exact neighborhood buckets can be expanded. -/

namespace OrdinalRay

open SimpleGraph Set Cardinal
open scoped Cardinal

universe u

/-- Every infinite subsequence of buckets with cardinalities tending to the
ambient cardinal has a union of the ambient size. -/
theorem large_union_from_cofinal_bucket_sizes {X : Type u} (bucket : ℕ → Set X)
    (grows : ∀ c < #X, ∃ N : ℕ, ∀ n ≥ N, c < #(bucket n))
    (I : Set ℕ) (infinite : I.Infinite) : #X ≤ #(⋃ n ∈ I, bucket n) := by
  classical
  by_contra h
  have small : #(⋃ n ∈ I, bucket n) < #X := lt_of_not_ge h
  obtain ⟨N, later⟩ := grows _ small
  obtain ⟨n, hn, outside⟩ := infinite.exists_notMem_finset (Finset.range N)
  have large : N ≤ n := Nat.le_of_not_gt (fun h => outside (Finset.mem_range.mpr h))
  have subset : bucket n ⊆ ⋃ i ∈ I, bucket i :=
    fun x hx => Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, hx⟩⟩
  exact (later n large).not_ge (Cardinal.mk_le_mk_of_subset subset)

/-- If every infinite set of representatives accounts for a full-size set
of left vertices, selecting an independent subsequence on each side gives
a full-size left side and an infinite right side with no crossing edge. -/
theorem rectangle_from_weighted_representatives {X Y : Type u}
    (G : SimpleGraph (X ⊕ Y)) (rayless : ¬ HasRay G)
    (left : ℕ ↪ X) (right : ℕ ↪ Y) (bucket : ℕ → Set X)
    (same : ∀ n, ∀ x ∈ bucket n, ∀ y,
      G.Adj (Sum.inl x) (Sum.inr y) ↔ G.Adj (Sum.inl (left n)) (Sum.inr y))
    (heavy : ∀ I : Set ℕ, I.Infinite → #X ≤ #(⋃ n ∈ I, bucket n)) :
    ∃ A : Set X, ∃ B : Set Y, #X ≤ #A ∧ B.Infinite ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  let put (p : Fin 2 × ℕ) : X ⊕ Y :=
    if p.1 = 0 then Sum.inl (left p.2) else Sum.inr (right p.2)
  have inj : Function.Injective put := by
    rintro ⟨i, n⟩ ⟨j, m⟩
    fin_cases i <;> fin_cases j <;> simp [put, left.injective.eq_iff, right.injective.eq_iff]
  have none : ¬ HasRay (G.comap put) := by
    rintro ⟨g, gi, ge⟩
    exact rayless ⟨fun n => put (g n), inj.comp gi, ge⟩
  obtain ⟨S, indep, infinitely⟩ := (ray_or_finite_columns 2 (G.comap put)).resolve_left none
  let I : Set ℕ := {n | ((0 : Fin 2), n) ∈ S}
  let J : Set ℕ := {n | ((1 : Fin 2), n) ∈ S}
  have iInf : I.Infinite := infinitely 0
  have jInf : J.Infinite := infinitely 1
  refine ⟨⋃ n ∈ I, bucket n, right '' J, heavy I iInf, jInf.image right.injective.injOn, ?_⟩
  intro x hx y hy edge
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hnI, hxb⟩ := Set.mem_iUnion.mp hn
  obtain ⟨m, hmJ, rfl⟩ := hy
  have ne : ((0 : Fin 2), n) ≠ (1, m) := by simp
  have noEdge := (isIndepSet_iff _).mp indep hnI hmJ ne
  apply noEdge
  change G.Adj (put (0,n)) (put (1,m))
  simpa [put] using (same n x hxb (right m)).mp edge

end OrdinalRay

#print axioms OrdinalRay.large_union_from_cofinal_bucket_sizes
#print axioms OrdinalRay.rectangle_from_weighted_representatives
