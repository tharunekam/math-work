import CliqueComponents
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Sum

namespace CliqueSchurMatrix

variable {F I J V : Type*} [Field F] [Fintype I] [Fintype J] [Fintype V]

private def pack (I : Type*) : ((I → F) × F) →ₗ[F] ((I ⊕ Unit) → F) where
  toFun x := Sum.elim x.1 (fun _ => x.2)
  map_add' x y := by funext j; cases j <;> rfl
  map_smul' a x := by funext j; cases j <;> rfl

private def unpack (I : Type*) : ((I ⊕ Unit) → F) →ₗ[F] ((I → F) × F) where
  toFun x := (fun i => x (.inl i), x (.inr ()))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def column (b : I → F) : F →ₗ[F] (I → F) :=
  (LinearMap.id : F →ₗ[F] F).smulRight b

private def row (c : J → F) : (J → F) →ₗ[F] F :=
  (LinearMap.proj ()).comp (Matrix.of (fun (_ : Unit) j => c j)).mulVecLin

/-- A Schur pivot uses different row and column index sets. Neither the
selected row/column maps nor the ambient fitting matrix must be symmetric. -/
theorem rank_schur_correction (M : Matrix V V F) (rr : I → V) (cc : J → V)
    (u v : V) (hp : M u v = 1) :
    (Matrix.of (fun i j => M (rr i) (cc j) - M (rr i) v * M u (cc j))).rank + 1 ≤ M.rank := by
  classical
  let A := M.submatrix rr cc
  let B := column (fun i => M (rr i) v)
  let C := row (fun j => M u (cc j))
  let S := Matrix.of (fun i j => M (rr i) (cc j) - M (rr i) v * M u (cc j))
  let er : I ⊕ Unit → V := Sum.elim rr (fun _ => u)
  let ec : J ⊕ Unit → V := Sum.elim cc (fun _ => v)
  let N := M.submatrix er ec
  let T := CliqueComponents.unitBlock A.mulVecLin B C
  have hS : S.mulVecLin = A.mulVecLin - B.comp C := by
    apply LinearMap.ext
    intro x
    funext i
    change (∑ j, (M (rr i) (cc j) - M (rr i) v * M u (cc j))*x j) =
      (∑ j, M (rr i) (cc j)*x j) - (∑ j, M u (cc j)*x j) * M (rr i) v
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    apply congrArg (fun a : F => (∑ j, M (rr i) (cc j)*x j) - a)
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  have hT : T = (unpack I).comp (N.mulVecLin.comp (pack J)) := by
    apply LinearMap.ext
    rintro ⟨x,t⟩
    apply Prod.ext
    · funext i
      change (∑ j, M (rr i) (cc j)*x j) + t*M (rr i) v =
        ∑ j : J ⊕ Unit, M (rr i) (ec j) * (Sum.elim x (fun _ => t) j)
      simp [Fintype.sum_sum_type, ec, mul_comm]
    · change (∑ j, M u (cc j)*x j) + t =
        ∑ j : J ⊕ Unit, M u (ec j) * (Sum.elim x (fun _ => t) j)
      simp [Fintype.sum_sum_type, ec, hp]
  have hinc : LinearMap.range T ≤ (LinearMap.range N.mulVecLin).map (unpack I) := by
    rw [hT]
    rintro y ⟨z,rfl⟩
    exact ⟨N.mulVecLin (pack J z), ⟨pack J z,rfl⟩,rfl⟩
  calc
    S.rank + 1 = Module.finrank F (LinearMap.range T) := by
      change Module.finrank F (LinearMap.range S.mulVecLin) + 1 = _
      rw [hS]
      exact (CliqueComponents.rank_unitBlock A.mulVecLin B C).symm
    _ ≤ Module.finrank F ((LinearMap.range N.mulVecLin).map (unpack I)) :=
      Submodule.finrank_mono hinc
    _ ≤ N.rank := Submodule.finrank_map_le (unpack I) _
    _ ≤ M.rank := M.rank_submatrix_le er ec

end CliqueSchurMatrix

#print axioms CliqueSchurMatrix.rank_schur_correction
