import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
A genuine real-plane obstruction for nine sites with equal-index-sum distance
identities. This is a necessary-condition lemma, not Erdos1082(i).
-/

open scoped EuclideanGeometry
open Matrix

namespace HankelPatterns

noncomputable section

def ix0 (i : Fin 7) : Fin 9 := ⟨i.val, by omega⟩
def ix1 (i : Fin 7) : Fin 9 := ⟨i.val + 1, by omega⟩
def ix2 (i : Fin 7) : Fin 9 := ⟨i.val + 2, by omega⟩

def differenceMatrix (p : Fin 9 → ℝ²) : Matrix (Fin 7) (Fin 7) ℝ :=
  fun i j => dist (p (ix1 i)) (p (ix1 j)) ^ 2 -
    dist (p (ix2 i)) (p (ix0 j)) ^ 2

private def leftFactor (p : Fin 9 → ℝ²) : Matrix (Fin 7) (Fin 6) ℝ :=
  fun i => ![‖p (ix1 i)‖ ^ 2 - ‖p (ix2 i)‖ ^ 2, 1,
    -2 * p (ix1 i) 0, -2 * p (ix1 i) 1,
    2 * p (ix2 i) 0, 2 * p (ix2 i) 1]

private def rightFactor (p : Fin 9 → ℝ²) : Matrix (Fin 6) (Fin 7) ℝ :=
  fun k j => ![1, ‖p (ix1 j)‖ ^ 2 - ‖p (ix0 j)‖ ^ 2,
    p (ix1 j) 0, p (ix1 j) 1, p (ix0 j) 0, p (ix0 j) 1] k

private theorem factorization (p : Fin 9 → ℝ²) :
    differenceMatrix p = leftFactor p * rightFactor p := by
  ext i j
  simp [differenceMatrix, leftFactor, rightFactor, Matrix.mul_apply,
    Fin.sum_univ_succ, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  ring

theorem differenceMatrix_rank_le_six (p : Fin 9 → ℝ²) :
    (differenceMatrix p).rank ≤ 6 := by
  rw [factorization]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem no_nine_site_hankel_pattern (p : Fin 9 → ℝ²) (hp : Function.Injective p)
    (h : ∀ i j : Fin 7, j < i →
      dist (p (ix1 i)) (p (ix1 j)) = dist (p (ix2 i)) (p (ix0 j))) : False := by
  have ht : (differenceMatrix p).IsUpperTriangular := by
    intro i j hij
    simp [differenceMatrix, h i j hij]
  have hd : ∀ i, (differenceMatrix p).diag i ≠ 0 := by
    intro i
    have hn : p (ix2 i) ≠ p (ix0 i) := hp.ne (by
      intro he
      have hv := congrArg Fin.val he
      simp [ix2, ix0] at hv)
    simp [Matrix.diag, differenceMatrix, dist_ne_zero.mpr hn]
  have hr : (differenceMatrix p).rank = 7 := by
    simpa using Matrix.rank_mul_eq_right_of_isUpperTriangular
      (differenceMatrix p) (1 : Matrix (Fin 7) (Fin 7) ℝ) ht hd
  have hb := differenceMatrix_rank_le_six p
  omega

theorem no_nine_site_equal_sum_pattern (p : Fin 9 → ℝ²) (hp : Function.Injective p)
    (h : ∀ i j k l : Fin 9, i ≠ j → k ≠ l → i.val + j.val = k.val + l.val →
      dist (p i) (p j) = dist (p k) (p l)) : False := by
  apply no_nine_site_hankel_pattern p hp
  intro i j hij
  apply h
  · intro he
    have hv := congrArg Fin.val he
    simp only [ix1] at hv
    omega
  · intro he
    have hv := congrArg Fin.val he
    simp only [ix2, ix0] at hv
    omega
  · simp only [ix0, ix1, ix2]
    omega

#print axioms differenceMatrix_rank_le_six
#print axioms no_nine_site_hankel_pattern
#print axioms no_nine_site_equal_sum_pattern

end

end HankelPatterns
