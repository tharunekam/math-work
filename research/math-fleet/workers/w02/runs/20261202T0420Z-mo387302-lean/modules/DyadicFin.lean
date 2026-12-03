import DyadicTree
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace MO387302.Dyadic

open Matrix
open scoped MatrixOrder

noncomputable def ren (m : ℕ) := reindexAlgEquiv ℝ ℝ (encode m)

theorem ren_transpose (m : ℕ) (A : Mat (Bits m)) :
    ren m A.transpose = (ren m A).transpose := rfl

theorem ren_mono (m : ℕ) {A B : Mat (Bits m)} (h : A ≤ B) :
    ren m A ≤ ren m B := by
  rw [Matrix.le_iff, ← map_sub]
  exact (Matrix.le_iff.mp h).submatrix (encode m).symm

/-- Fin-indexed invariants used by the analytic construction. -/
structure Data (m : ℕ) where
  T : Mat (Fin (2^m))
  D : Mat (Fin (2^m))
  P : Mat (Fin (2^m))
  strict : ∀ i j, i ≤ j → T i j = 0
  gram : D.transpose * D ≤ (m : ℝ) • 1
  sym : -(1 : Mat (Fin (2^m))) ≤ T + T.transpose
  skew : T - T.transpose = D.transpose - D
  eigen : (T + T.transpose) * P = (m : ℝ) • P
  positive_entry : ∀ i j, 0 < P i j

noncomputable def finData (m : ℕ) : Data m where
  T := ren m (lower m)
  D := ren m (aux m)
  P := ren m (proj m)
  strict := by
    intro i j hij
    apply strictly_lower m ((encode m).symm i) ((encode m).symm j)
    simpa
  gram := by
    simpa only [map_mul, ren_transpose, map_smul, map_one] using ren_mono m (gram_le m)
  sym := by
    have hh := add_nonneg (symm_lower m) (proj_nonneg m)
    rw [sub_add_cancel] at hh
    have hl : -(1 : Mat (Bits m)) ≤ lower m + (lower m).transpose := by
      rw [neg_le_iff_add_nonneg]
      simpa only [add_comm,add_left_comm,add_assoc] using hh
    simpa [ren_transpose] using ren_mono m hl
  skew := by
    simpa only [map_sub, ren_transpose] using congrArg (ren m) (skew_gram m)
  eigen := by
    simpa only [map_mul,map_add,ren_transpose,map_smul] using congrArg (ren m) (proj_eigen m)
  positive_entry := by
    intro i j
    change 0 < proj m ((encode m).symm i) ((encode m).symm j)
    rw [proj_entries]
    positivity

end MO387302.Dyadic
