import Mathlib

/-!
# Rank obstruction for a square-free star matrix

A local adjacency pattern on the directions incident to a vertex can have a
unit diagonal while never having two opposite off-diagonal entries nonzero.
If it factors through a space with r coordinates, the two sets of coordinate
factors below give a factorization of the identity through r² coordinates.
-/

open scoped BigOperators

namespace Erdos86.FoolingSet

/-- A unit-diagonal fooling-set matrix has at most the square of the number
of coordinates in any rank factorization. -/
theorem card_le_factor_width_sq {I K : Type*} [Fintype I] [Fintype K]
    (A : Matrix I K ℝ) (B : Matrix K I ℝ)
    (diag : ∀ i, (A * B) i i = 1)
    (off : ∀ i j, i ≠ j → (A * B) i j * (A * B) j i = 0) :
    Fintype.card I ≤ Fintype.card K ^ 2 := by
  classical
  let P : Matrix I (K × K) ℝ := fun i k => A i k.1 * B k.2 i
  let Q : Matrix (K × K) I ℝ := fun k j => B k.1 j * A j k.2
  have entry (i j : I) : (P * Q) i j = (A * B) i j * (A * B) j i := by
    change (∑ k : K × K, (A i k.1 * B k.2 i) * (B k.1 j * A j k.2)) =
      (∑ s : K, A i s * B s j) * (∑ t : K, A j t * B t i)
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have identity : P * Q = 1 := by
    ext i j
    rw [entry]
    by_cases h : i = j
    · subst j
      simp [diag]
    · simp [Matrix.one_apply, h, off i j h]
  calc
    Fintype.card I = (1 : Matrix I I ℝ).rank := Matrix.rank_one.symm
    _ = (P * Q).rank := congrArg Matrix.rank identity.symm
    _ ≤ P.rank := Matrix.rank_mul_le_left P Q
    _ ≤ Fintype.card (K × K) := Matrix.rank_le_card_width P
    _ = Fintype.card K ^ 2 := by rw [Fintype.card_prod, pow_two]

/-- The size of a square-free local star matrix cannot exceed its squared
real rank. This statement puts no symmetry assumptions on the matrix. -/
theorem card_le_rank_sq {I : Type*} [Fintype I] (M : Matrix I I ℝ)
    (diag : ∀ i, M i i = 1)
    (off : ∀ i j, i ≠ j → M i j * M j i = 0) :
    Fintype.card I ≤ M.rank ^ 2 := by
  classical
  let S : Submodule ℝ (I → ℝ) := Submodule.span ℝ (Set.range M.col)
  let b := Module.finBasis ℝ S
  let column (j : I) : S := ⟨M.col j, Submodule.subset_span (Set.mem_range_self j)⟩
  let ev (i : I) : S →ₗ[ℝ] ℝ := (LinearMap.proj i).comp S.subtype
  let A : Matrix I (Fin (Module.finrank ℝ S)) ℝ := fun i k => ev i (b k)
  let B : Matrix (Fin (Module.finrank ℝ S)) I ℝ := fun k j => b.repr (column j) k
  have factor : A * B = M := by
    ext i j
    change (∑ k, ev i (b k) * b.repr (column j) k) = M i j
    calc
      _ = ∑ k, b.repr (column j) k * ev i (b k) := by
        apply Finset.sum_congr rfl
        intro k _
        exact mul_comm _ _
      _ = ev i (column j) := by
        simpa only [map_sum, map_smul, smul_eq_mul] using
          congrArg (fun x : S => ev i x) (b.sum_repr (column j))
      _ = M i j := rfl
  have result := card_le_factor_width_sq A B
    (by simpa only [factor] using diag) (by simpa only [factor] using off)
  rw [M.rank_eq_finrank_span_cols]
  simpa only [Fintype.card_fin] using result

end Erdos86.FoolingSet

#print axioms Erdos86.FoolingSet.card_le_factor_width_sq
#print axioms Erdos86.FoolingSet.card_le_rank_sq
