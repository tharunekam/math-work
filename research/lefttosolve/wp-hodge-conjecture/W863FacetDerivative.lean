import W863FacetOrientation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Abel

/-! The derivative of the barycentric face in the affine integration coordinates.
Its outward-first Jacobian, in the standard bases, is the signed edge matrix. -/

namespace W863FacetDerivative

open OMA.S_wp_hodge_conjecture W863SimplexFaces W863FacetOrientation
open scoped BigOperators

noncomputable def coord {j : ℕ} (a : Fin j) : Param j →L[ℝ] ℝ := ContinuousLinearMap.proj a

noncomputable def linearPart {j : ℕ} (d : Fin (j+2)) : Param j →L[ℝ] Param (j+1) :=
  ContinuousLinearMap.pi (Fin.cases
    (Fin.cons (-(∑ a : Fin j, coord a)) (fun a => coord a))
    (fun i : Fin (j+1) => i.insertNth 0 (fun a => coord a)) d)

theorem displacement {j : ℕ} (d : Fin (j+2)) (v : Param j) :
    faceAffine d v - faceAffine d 0 = linearPart d v := by
  refine Fin.cases ?_ (fun i => ?_) d
  · funext b
    refine Fin.cases ?_ (fun a => ?_) b
    · change (1 - ∑ a, v a) - (1 - ∑ a, (0 : Param j) a) =
        (-(∑ a : Fin j, coord a)) v
      simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero, neg_apply, sum_apply,
        coord, ContinuousLinearMap.proj_apply]
      abel
    · change v a - 0 = v a
      exact sub_zero _
  · funext b
    by_cases equal : b = i
    · subst b
      change i.insertNth (α := fun _ : Fin (j+1) => ℝ) 0 v i - i.insertNth (α := fun _ : Fin (j+1) => ℝ) 0 (0 : Param j) i =
        (i.insertNth (α := fun _ : Fin (j+1) => Param j →L[ℝ] ℝ) (0 : Param j →L[ℝ] ℝ) (fun a => coord a) i) v
      simp
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq equal
      change i.insertNth (α := fun _ : Fin (j+1) => ℝ) 0 v (i.succAbove a) - i.insertNth (α := fun _ : Fin (j+1) => ℝ) 0 (0 : Param j) (i.succAbove a) =
        (i.insertNth (α := fun _ : Fin (j+1) => Param j →L[ℝ] ℝ) (0 : Param j →L[ℝ] ℝ) (fun a => coord a) (i.succAbove a)) v
      simp [coord]

theorem face_hasFDerivAt {j : ℕ} (d : Fin (j+2)) (u : Param j) :
    HasFDerivAt (faceAffine d) (linearPart d) u := by
  have eq : faceAffine d = fun v => linearPart d v + faceAffine d 0 :=
    funext fun v => sub_eq_iff_eq_add.mp (displacement d v)
  rw [eq]
  exact (hasFDerivAt_add_const_iff (faceAffine d 0)).mpr (linearPart d).hasFDerivAt

theorem derivative_axis {j : ℕ} (d : Fin (j+2)) (u : Param j) (a : Fin j) :
    fderiv ℝ (faceAffine d) u (Pi.single a 1) = edgeFrame d a.succ := by
  rw [(face_hasFDerivAt d u).fderiv]
  exact (displacement d (Pi.single a 1)).symm

noncomputable def derivativeFrame {j : ℕ} (d : Fin (j+2)) (u : Param j) :
    Matrix (Fin (j+1)) (Fin (j+1)) ℝ :=
  Fin.cons (outward d) (fun a => fderiv ℝ (faceAffine d) u (Pi.single a 1))

theorem derivativeFrame_eq {j : ℕ} (d : Fin (j+2)) (u : Param j) :
    derivativeFrame d u = edgeFrame d := by
  funext i
  exact Fin.cases rfl (fun a => derivative_axis d u a) i

theorem determinant_derivativeFrame {j : ℕ} (d : Fin (j+2)) (u : Param j) :
    (derivativeFrame d u).det = (-1 : ℝ)^d.val :=
  (congrArg Matrix.det (derivativeFrame_eq d u)).trans (determinant d)

end W863FacetDerivative
