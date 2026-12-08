import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

namespace Erdos77PaleyIntegral
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def adjacency (i j : Fin 17) : ℤ :=
  if ([1,2,4,8,9,13,15,16] : List ℕ).contains ((j.val + 17 - i.val) % 17) then 1 else 0

def witness : Matrix (Fin 17) (Fin 17) ℤ := fun i j =>
  if i = j then (#[-2,-4,-2,0,-4,0,0,0,-2,-2,0,0,0,-4,0,-2,-4] : Array ℤ).getD i.val 0 else adjacency i j

def columns : Matrix (Fin 17) (Fin 13) ℤ := fun i j =>
  (#[1,-2,1,0,1,0,0,0,1,1,0,0,0,-1,1,1,1,0,1,0,0,0,1,1,0,0,2,1,-2,1,1,0,1,0,0,0,1,1,0,2,0,1,0,1,1,0,1,0,0,0,1,1,-1,1,1,1,-4,1,1,0,1,0,0,0,1,2,0,0,1,1,0,1,1,0,1,0,0,0,2,0,1,0,1,1,0,1,1,0,1,0,0,1,0,0,1,0,1,1,0,1,1,0,1,0,2,1,0,0,1,0,1,1,-2,1,1,0,1,2,1,0,0,0,1,0,1,1,-2,1,1,0,1,0,1,0,0,0,1,0,1,1,0,1,1,1,0,1,1,0,0,0,1,0,1,1,0,1,1,0,0,1,1,0,0,0,1,0,1,1,0,1,1,0,0,1,1,0,0,0,1,0,1,1,2,0,0,0,0,1,1,0,0,0,1,0,1,1,1,1,0,0,0,1,1,0,0,0,1,0,1,1,0,1,0,0,0,1,1,0,0,0,1] : Array ℤ).getD (i.val * 13 + j.val) 0

def coefficients : Matrix (Fin 13) (Fin 17) ℤ := fun i j =>
  (#[0,2,0,0,0,0,0,0,0,0,0,0,0,-2,2,-1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,-2,2,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,-2,2,0,0,0,1,0,0,0,0,0,0,0,0,0,1,1,-1,1,0,-1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,-1,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,-1,1,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,3,-1,0,-1,0,-1,0,0,0,0,0,1,0,0,0,0,0,2,-3,2,-3,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,-2,0,0,0,0,0,0,0,0,0,1,0,0,0,-2,0,1,0,0,-1,0,0,0,0,0,0,0,0,1,0,0,1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,-1,1,-2] : Array ℤ).getD (i.val * 17 + j.val) 0

private def table {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

private theorem table_sound {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) (h : table A B = true) : A = B := by
  unfold table at h
  funext i j
  have row := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp row j (List.mem_finRange j))

theorem integer_factorization : witness = columns * coefficients := by
  exact table_sound _ _ (by decide +kernel)

def lift {m n : Type*} (K : Type*) [Ring K] (A : Matrix m n ℤ) : Matrix m n K :=
  fun i j => (Int.castRingHom K) (A i j)

theorem lifted_factorization (K : Type*) [Ring K] :
    lift K witness = lift K columns * lift K coefficients := by
  ext i j
  have h := congrArg (Int.castRingHom K) (congrFun (congrFun integer_factorization i) j)
  simpa only [lift, Matrix.mul_apply, map_sum, map_mul] using h

theorem uniform_rank_upper (K : Type*) [Field K] :
    ∃ M : Matrix (Fin 17) (Fin 17) K,
      (∀ i j, i ≠ j → M i j = (Int.castRingHom K) (adjacency i j)) ∧ M.rank ≤ 13 := by
  refine ⟨lift K witness, ?_, ?_⟩
  · intro i j h
    simp [lift, witness, h]
  · rw [lifted_factorization]
    exact (Matrix.rank_mul_le_left _ _).trans (lift K columns).rank_le_width

end Erdos77PaleyIntegral

#print axioms Erdos77PaleyIntegral.integer_factorization
#print axioms Erdos77PaleyIntegral.lifted_factorization
#print axioms Erdos77PaleyIntegral.uniform_rank_upper
