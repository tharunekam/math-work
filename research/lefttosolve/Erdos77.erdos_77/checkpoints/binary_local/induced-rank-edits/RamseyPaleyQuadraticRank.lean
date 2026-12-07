import RamseyPaleySchurField
import RamseyPaleyQuadraticCertificate
import Mathlib.Analysis.Real.Sqrt

namespace Erdos77PaleyQuadratic

open Erdos77PaleyBase Erdos77PaleyMinor

def evaluate {K : Type} [Field K] (z : K) (x : Pair) : K := (x.1:K)+(x.2:K)*z

private theorem evaluate_plus {K : Type} [Field K] (z : K) (x y : Pair) :
    evaluate z (plus x y)=evaluate z x+evaluate z y := by
  simp only [evaluate,plus,Int.cast_add]
  ring

private theorem evaluate_times {K : Type} [Field K] (z : K) (root : z^2=z+4)
    (x y : Pair) : evaluate z (times x y)=evaluate z x*evaluate z y := by
  simp only [evaluate,times,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination -(x.2:K)*(y.2:K)*root

private theorem evaluate_total {K : Type} [Field K] (z : K) (xs : List Pair) :
    evaluate z (total xs)=(xs.map (evaluate z)).sum := by
  induction xs with
  | nil => simp [total,evaluate]
  | cons h xs ih => simp only [total,evaluate_plus,List.map_cons,List.sum_cons,ih]

def rootMatrix {K : Type} [Field K] (z : K) : Matrix (Fin 17) (Fin 17) K :=
  fun i j => evaluate z (completion i j)

theorem off_diagonal {K : Type} [Field K] (z : K) (x y : Fin 17) (ne : x≠y) :
    rootMatrix z x y=(graphEntry x y : K) := by
  cases e : red x.val y.val <;> simp [rootMatrix,completion,graphEntry,evaluate,ne,e]

/-- Over any field of characteristic different from two containing a root
of z²=z+4 the constant diagonal z attains rank nine. -/
theorem rank_nine_at_quadratic_root {K : Type} [Field K] (two : (2:K)≠0) (z : K)
    (root : z^2=z+4) : (rootMatrix z).rank=9 := by
  let F : Matrix (Fin 17) (Fin 9) K := fun i h => evaluate z (left i h)
  let G : Matrix (Fin 9) (Fin 17) K := fun h j => evaluate z (right h j)
  have factor : F*G=(8:K) • rootMatrix z := by
    ext i j
    have exactPair := congrArg (evaluate z) (integral_factorization i j)
    rw [evaluate_total] at exactPair
    simp only [List.map_map,Function.comp_def,evaluate_times z root,← Fin.sum_univ_def] at exactPair
    simpa [F,G,Matrix.mul_apply,rootMatrix,evaluate] using exactPair
  have eight : (8:K)≠0 := by
    rw [show (8:K)=(2:K)^3 by norm_num]
    exact pow_ne_zero _ two
  have upper := (Matrix.rank_mul_le_left F G).trans F.rank_le_width
  rw [factor,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr eight)] at upper
  exact Nat.le_antisymm upper (rank_nine_of_two_ne_zero two _ (off_diagonal z))

/-- The minimum ordinary real rank of any diagonal completion of the actual
Paley(17) adjacency entries is exactly nine. -/
theorem real_diagonal_minimum :
    (∀ M : Matrix (Fin 17) (Fin 17) ℝ, (∀ x y, x≠y → M x y=(graphEntry x y:ℝ)) → 9≤M.rank) ∧
    ∃ M : Matrix (Fin 17) (Fin 17) ℝ,
      (∀ x y, x≠y → M x y=(graphEntry x y:ℝ)) ∧ M.rank=9 := by
  let z : ℝ := (1+Real.sqrt 17)/2
  have root : z^2=z+4 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤17)
    dsimp [z]
    nlinarith
  exact ⟨fun M => rank_nine_of_two_ne_zero (by norm_num : (2:ℝ)≠0) M,
    rootMatrix z,off_diagonal z,rank_nine_at_quadratic_root (by norm_num) z root⟩

end Erdos77PaleyQuadratic

#print axioms Erdos77PaleyQuadratic.rank_nine_at_quadratic_root
#print axioms Erdos77PaleyQuadratic.real_diagonal_minimum
