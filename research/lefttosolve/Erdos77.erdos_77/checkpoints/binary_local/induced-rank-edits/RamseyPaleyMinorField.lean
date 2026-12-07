import RamseyPaleyIntegralMinor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

namespace Erdos77PaleyMinor

open Erdos77PaleyBase

/-- The fixed integral right inverse survives reduction into any field. -/
theorem cast_right_inverse (K : Type) [Field K] :
    (fun i j => (entry i j : K) : Matrix (Fin 8) (Fin 8) K) *
      (fun i j => (inverse i j : K) : Matrix (Fin 8) (Fin 8) K) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have integral : (∑ h : Fin 8, entry i h * inverse h j) = if i=j then (1:Int) else 0 := by
    rw [Fin.sum_univ_def]
    exact integer_inverse i j
  calc
    _ = ((∑ h : Fin 8, entry i h * inverse h j : Int) : K) := by
      simp only [Int.cast_sum,Int.cast_mul]
    _ = ((if i=j then (1:Int) else 0) : K) := congrArg (fun z : Int => (z : K)) integral
    _ = _ := by by_cases eq : i=j <;> simp [eq]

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
    calc
      _ = ((if red (row removed i).val (col removed j).val then (1:Int) else 0) : K) := by
        cases red (row removed i).val (col removed j).val <;> simp
      _ = _ := congrArg (fun z : Int => (z : K)) (translated removed i j)
  exact full.trans (project ▸ M.rank_submatrix_le (row removed) (col removed))

def bitEntry (v w : Fin 17) : Nat := if red v.val w.val then 1 else 0
def binaryAdj : Matrix (Fin 17) (Fin 17) (ZMod 2) := fun v w => (bitEntry v w : ZMod 2)

/-- The uniform all-field rank lower bound is attained by the unmodified
ordinary Paley adjacency matrix over the binary field. -/
theorem binary_rank_exact : binaryAdj.rank=8 := by
  let F : Matrix (Fin 17) (Fin 8) (ZMod 2) := fun i j => (coefficient i j : ZMod 2)
  let B : Matrix (Fin 8) (Fin 17) (ZMod 2) := fun i j =>
    ((if red i.val j.val then 1 else 0 : Nat) : ZMod 2)
  have factor : F*B=binaryAdj := by
    ext v w
    rw [Matrix.mul_apply]
    have eq : bitEntry v w = (∑ i : Fin 8, coefficient v i * (if red i.val w.val then 1 else 0))%2 := by
      rw [Fin.sum_univ_def]
      exact binary_row_span v w
    have cast := congrArg (fun a : Nat => (a : ZMod 2)) eq
    simpa only [F,B,binaryAdj,ZMod.natCast_mod,Nat.cast_sum,Nat.cast_mul] using cast.symm
  apply Nat.le_antisymm
  · rw [← factor]
    exact (Matrix.rank_mul_le_left F B).trans F.rank_le_width
  · apply rank_after_puncture 0
    intro x y _ _ _
    change ((if red x.val y.val then 1 else 0 : Nat) : ZMod 2) = _
    cases red x.val y.val <;> simp

end Erdos77PaleyMinor

#print axioms Erdos77PaleyMinor.cast_right_inverse
#print axioms Erdos77PaleyMinor.rank_after_puncture
#print axioms Erdos77PaleyMinor.binary_rank_exact
