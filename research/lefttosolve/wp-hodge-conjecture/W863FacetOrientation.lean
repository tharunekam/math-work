import W863SimplexFaces
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Boundary orientation for the registered affine face maps, with the outward
transversal placed first. On face zero the transversal is e₀ (increasing the sum);
on face i+1 it is −eᵢ (decreasing the coordinate omitted on that face). -/

namespace W863FacetOrientation

open OMA.S_wp_hodge_conjecture W863SimplexFaces
open scoped BigOperators

def outward {j : ℕ} (d : Fin (j+2)) : Param (j+1) :=
  Fin.cases (fun b => if b = 0 then 1 else 0)
    (fun i b => if b = i then -1 else 0) d

/-- After the outward transversal, take in order the edges obtained by applying
the actual affine face map to the origin and the coordinate vertices. -/
noncomputable def edgeFrame {j : ℕ} (d : Fin (j+2)) :
    Matrix (Fin (j+1)) (Fin (j+1)) ℝ :=
  Fin.cons (outward d) (fun a => faceAffine d (Pi.single a 1) - faceAffine d 0)

private theorem cofactor {j : ℕ} (A : Matrix (Fin (j+1)) (Fin (j+1)) ℝ)
    (a : Fin (j+1)) (c : ℝ) (head : ∀ b, A 0 b = if b = a then c else 0)
    (minor : A.submatrix Fin.succ a.succAbove = 1) :
    A.det = (-1 : ℝ)^a.val * c := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single a]
  · rw [head a, if_pos rfl, minor, Matrix.det_one, mul_one]
  · intro b _ hba
    rw [head b, if_neg hba, mul_zero, zero_mul]
  · simp

private theorem zero_minor (j : ℕ) :
    (edgeFrame (0 : Fin (j+2))).submatrix Fin.succ (0 : Fin (j+1)).succAbove = 1 := by
  ext a b
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ i, Pi.single a (1 : ℝ) i) (Pi.single a (1 : ℝ)) b.succ -
      Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ i, (0 : Param j) i) (0 : Param j) b.succ = _
  rw [Fin.cons_succ, Fin.cons_succ]
  change Pi.single (M := fun _ : Fin j => ℝ) a 1 b - 0 = _
  rw [sub_zero]
  exact Matrix.one_eq_pi_single.symm

private theorem succ_minor {j : ℕ} (i : Fin (j+1)) :
    (edgeFrame i.succ).submatrix Fin.succ i.succAbove = 1 := by
  ext a b
  change i.insertNth (α := fun _ : Fin (j+1) => ℝ) 0 (Pi.single a (1 : ℝ)) (i.succAbove b) -
    i.insertNth (α := fun _ : Fin (j+1) => ℝ) 0 (0 : Param j) (i.succAbove b) = _
  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  change Pi.single (M := fun _ : Fin j => ℝ) a 1 b - 0 = _
  rw [sub_zero]
  exact Matrix.one_eq_pi_single.symm

/-- The outward-first determinant agrees exactly with the sign in the boundary
operator, including both oriented ends when the original simplex is an interval. -/
theorem determinant {j : ℕ} (d : Fin (j+2)) :
    (edgeFrame d).det = (-1 : ℝ)^d.val := by
  refine Fin.cases ?_ (fun i => ?_) d
  · calc
      (edgeFrame (0 : Fin (j+2))).det = (-1 : ℝ)^(0 : ℕ) * 1 :=
        cofactor _ 0 1 (fun _ => rfl) (zero_minor j)
      _ = _ := mul_one _
  · calc
      (edgeFrame i.succ).det = (-1 : ℝ)^i.val * (-1) :=
        cofactor _ i (-1) (fun _ => rfl) (succ_minor i)
      _ = _ := (pow_succ (-1 : ℝ) i.val).symm

end W863FacetOrientation
