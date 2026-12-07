import RamseyPaleyMinorField
import RamseyPaleySchurCertificates
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Erdos77PaleyMinor

/-- A full-size invertible minor completely determines all entries of a
matrix whose rank is at most the order of that minor. -/
theorem interpolate_of_rank_le {V W K : Type} [Fintype V] [Fintype W] [Field K]
    {n : Nat} (M : Matrix V W K) (u : Fin n → V) (w : Fin n → W) (Q : Matrix (Fin n) (Fin n) K)
    (left : Q*M.submatrix u w=1) (right : M.submatrix u w*Q=1) (rankBound : M.rank≤n)
    (x : V) (y : W) :
    M x y = ∑ h : Fin n, (∑ g : Fin n, M x (w g)*Q g h)*M (u h) y := by
  classical
  let A := M.submatrix u w
  let B : Matrix (Fin n) (Fin 1) K := fun i _ => M (u i) y
  let C : Matrix (Fin 1) (Fin n) K := fun _ j => M x (w j)
  let D : Matrix (Fin 1) (Fin 1) K := fun _ _ => M x y
  let ur : Fin n ⊕ Fin 1 → V := Sum.elim u (fun _ => x)
  let wc : Fin n ⊕ Fin 1 → W := Sum.elim w (fun _ => y)
  have block : M.submatrix ur wc = Matrix.fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  have upper := (M.rank_submatrix_le ur wc).trans rankBound
  rw [block] at upper
  have zero : (Matrix.fromBlocks A B C D).det=0 := by
    by_contra nonzero
    rw [Matrix.rank_of_det_ne_zero nonzero,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at upper
    omega
  have detA : A.det≠0 := by
    have h : A.det*Q.det=1 := by simpa only [Matrix.det_mul,Matrix.det_one] using congrArg Matrix.det right
    intro bad
    rw [bad,zero_mul] at h
    exact zero_ne_one h
  letI : Invertible A := ⟨Q,left,right⟩
  rw [Matrix.det_fromBlocks₁₁] at zero
  have minor : (D-C*Q*B).det = 0 := (mul_eq_zero.mp zero).resolve_left detA
  rw [Matrix.det_unique] at minor
  exact sub_eq_zero.mp minor

private def P (K : Type) [Field K] : Matrix (Fin 8) (Fin 8) K := fun i j => (entry i j : K)
private def Q (K : Type) [Field K] : Matrix (Fin 8) (Fin 8) K := fun i j => (inverse i j : K)

private theorem left_cast (K : Type) [Field K] : Q K * P K = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have h : (∑ g : Fin 8, inverse i g * entry g j) = if i=j then (1:Int) else 0 := by
    rw [Fin.sum_univ_def]
    exact inverse_left i j
  have hc := congrArg (fun a : Int => (a:K)) h
  by_cases e : i=j <;> simpa [P,Q,e] using hc

private theorem physical_interpolation {K : Type} [Field K] (M : Matrix (Fin 17) (Fin 17) K)
    (off : ∀ x y, x≠y → M x y=(graphEntry x y:K)) (low : M.rank≤8)
    (v x y : Fin 17) :
    M x y = ∑ h : Fin 8, (∑ g : Fin 8, M x (col v g)*(inverse g h : K))*M (row v h) y := by
  have physical : M.submatrix (row v) (col v) = P K := by
    ext i j
    exact (off _ _ (addresses v i j).2.2.1).trans
      (congrArg (fun a : Int => (a : K)) (translated v i j))
  apply interpolate_of_rank_le M (row v) (col v) (Q K) _ _ low
  · rw [physical]
    exact left_cast K
  · rw [physical]
    exact cast_right_inverse K

private theorem cast_interpolate (K : Type) [Field K] (A : Fin 17 → Fin 17 → Int)
    (v x y : Fin 17) :
    (interpolate A v x y : K) =
      ∑ h : Fin 8, (∑ g : Fin 8, (A x (col v g) : K)*(inverse g h : K))*(A (row v h) y : K) := by
  simp only [interpolate,← Fin.sum_univ_def,Int.cast_sum,Int.cast_mul]

/-- In any field a rank-eight diagonal completion of Paley(17) must have
every diagonal entry equal to four in the field. -/
theorem rank_eight_forces_diagonal {K : Type} [Field K] (M : Matrix (Fin 17) (Fin 17) K)
    (off : ∀ x y, x≠y → M x y=(graphEntry x y : K)) (low : M.rank≤8) (v : Fin 17) :
    M v v=4 := by
  have interp := physical_interpolation M off low v v v
  have across (g : Fin 8) : M v (col v g) = (graphEntry v (col v g) : K) :=
    off _ _ (Ne.symm (addresses v g g).2.1)
  have down (h : Fin 8) : M (row v h) v = (graphEntry (row v h) v : K) :=
    off _ _ (addresses v h h).1
  simp only [across,down] at interp
  rw [← cast_interpolate K graphEntry v v v,forced_integer] at interp
  simpa only [Int.cast_ofNat] using interp

/-- In characteristic different from two every diagonal completion has
ordinary rank at least nine. Only off-diagonal entries are prescribed. -/
theorem rank_nine_of_two_ne_zero {K : Type} [Field K] (two : (2:K)≠0)
    (M : Matrix (Fin 17) (Fin 17) K) (off : ∀ x y, x≠y → M x y=(graphEntry x y : K)) :
    9≤M.rank := by
  by_contra! small
  have low : M.rank≤8 := by omega
  let A := fun (i j : Fin 17) => if i=j then (4:Int) else graphEntry i j
  have all (i j : Fin 17) : M i j=(A i j : K) := by
    by_cases e : i=j
    · subst j
      simpa only [A,if_pos rfl,Int.cast_ofNat] using rank_eight_forces_diagonal M off low i
    · simpa only [A,if_neg e] using off _ _ e
  have h := physical_interpolation M off low 10 8 5
  simp only [all] at h
  rw [← cast_interpolate K A 10 8 5] at h
  have value : interpolate A 10 8 5=4 := incompatible_integer.1
  have other : A 8 5=0 := by simpa only [A,if_neg (by decide : (8:Fin 17)≠5)] using incompatible_integer.2
  rw [value,other] at h
  have four : (2:K)*2=0 := by rw [show (2:K)*2=4 by norm_num]; simpa using h.symm
  exact (mul_ne_zero two two) four

end Erdos77PaleyMinor

#print axioms Erdos77PaleyMinor.interpolate_of_rank_le
#print axioms Erdos77PaleyMinor.rank_eight_forces_diagonal
#print axioms Erdos77PaleyMinor.rank_nine_of_two_ne_zero
