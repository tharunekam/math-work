module
public import RamseyPaleyIntegralMinor
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace Erdos77PaleyMinor

open Erdos77PaleyBase

/-- The fixed integral right inverse survives reduction into any field. -/
theorem cast_right_inverse (K : Type) [Field K] :
    Matrix.of (fun (i j : Fin 8) => (entry i j : K)) *
      Matrix.of (fun (i j : Fin 8) => (inverse i j : K)) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have integral : (∑ h : Fin 8, entry i h * inverse h j) = if i=j then (1:Int) else 0 := by
    rw [Fin.sum_univ_def]
    exact integer_inverse i j
  have cast := congrArg (fun z : Int => (z : K)) integral
  by_cases same : i=j <;> simpa [Matrix.of_apply,same] using cast

/-- Even the entire omitted row/column and all diagonal entries may vary.
The integral 8-by-8 off-diagonal minor remains, over every field. -/
theorem rank_after_puncture {K : Type} [Field K] (removed : Fin 17)
    (M : Matrix (Fin 17) (Fin 17) K)
    (agrees : ∀ x y, x≠removed → y≠removed → x≠y →
      M x y = if red x.val y.val then 1 else 0) : 8≤M.rank := by
  let P : Matrix (Fin 8) (Fin 8) K := fun i j => (entry i j : K)
  let Q : Matrix (Fin 8) (Fin 8) K := fun i j => (inverse i j : K)
  have eq : P*Q=1 := cast_right_inverse K
  have full := Matrix.rank_mul_le_left P Q
  rw [eq,Matrix.rank_one,Fintype.card_fin] at full
  have project : M.submatrix (row removed) (col removed) = P := by
    ext i j
    have ai := addresses removed i j
    have aj := addresses removed j j
    change M (row removed i) (col removed j) = (entry i j : K)
    rw [agrees _ _ ai.1 aj.2.1 ai.2.2.1]
    have cast := congrArg (fun z : Int => (z : K)) (translated removed i j)
    cases e : red (row removed i).val (col removed j).val <;> simpa [e] using cast
  exact full.trans (project ▸ M.rank_submatrix_le (row removed) (col removed))

end Erdos77PaleyMinor

#print axioms Erdos77PaleyMinor.cast_right_inverse
#print axioms Erdos77PaleyMinor.rank_after_puncture
