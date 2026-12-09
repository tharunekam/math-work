import W863CoordinateExterior
import W863FacetDerivative
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! Evaluation of a form on the actual oriented tangent axes of each simplex face.
For face zero we wedge the form with the sum of the coordinate covectors. This
sum annihilates every tangent and takes value one on the outward transversal.
The outward-first basis has determinant one, including in dimension one. -/

namespace W863FacetEvaluation

open OMA.S_wp_hodge_conjecture W863SimplexFaces W863FacetDerivative
open W863FacetOrientation W863CoordinateExterior
open scoped BigOperators

private theorem axis_entry {d : ℕ} (a b : Fin d) :
    axis a b = if b = a then 1 else 0 := by
  simp [axis, Pi.single_apply, eq_comm]

private theorem sum_axis {d : ℕ} (a : Fin d) : (∑ b, axis a b) = 1 := by
  simp [axis_entry]

private theorem upper_head (j : ℕ) : edgeFrame (0 : Fin (j+2)) 0 = axis 0 := by
  funext b
  exact (axis_entry 0 b).symm

private theorem upper_vector {j : ℕ} (a : Fin j) :
    edgeFrame (0 : Fin (j+2)) a.succ = axis a.succ - axis 0 := by
  funext b
  refine Fin.cases ?_ (fun i => ?_) b
  · change (1 - ∑ i, axis a i) - (1 - ∑ i, (0 : Param j) i) = axis a.succ 0 - axis 0 0
    simp [axis_entry, Ne.symm (Fin.succ_ne_zero a)]
  · change axis a i - 0 = axis a.succ i.succ - axis 0 i.succ
    simp [axis_entry]

private theorem lower_vector {j : ℕ} (i : Fin (j+1)) (a : Fin j) :
    edgeFrame i.succ a.succ = axis (i.succAbove a) := by
  funext b
  by_cases h : b = i
  · subst b
    change i.insertNth (α := fun _ => ℝ) 0 (axis a) i - i.insertNth (α := fun _ => ℝ) 0 (0 : Param j) i = axis (i.succAbove a) i
    simp [axis_entry, Ne.symm (Fin.succAbove_ne i a)]
  · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq h
    change i.insertNth (α := fun _ => ℝ) 0 (axis a) (i.succAbove c) - i.insertNth (α := fun _ => ℝ) 0 (0 : Param j) (i.succAbove c) =
      axis (i.succAbove a) (i.succAbove c)
    simp [axis_entry]

/-- For a coordinate face, its ordered tangent axes omit exactly the normal axis. -/
theorem lower {j : ℕ} (ω : AmbientForm (Param (j+1)) j) (i : Fin (j+1))
    (x : Param (j+1)) (u : Param j) :
    ω x (fun a => fderiv ℝ (faceAffine i.succ) u (axis a)) = coefficient ω i x := by
  apply congrArg (ω x)
  funext a
  exact (derivative_axis i.succ u a).trans (lower_vector i a)

private theorem real_top {d : ℕ} (L : Param d [⋀^Fin d]→ₗ[ℝ] ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det = 1) : L M = L axis := by
  let B := Pi.basisFun ℝ (Fin d)
  have value (v : Fin d → Param d) : L v = L B * (Matrix.of v).det := by
    calc
      L v = (L B • B.det) v :=
        congrArg (fun f : Param d [⋀^Fin d]→ₗ[ℝ] ℝ => f v) (L.eq_smul_basis_det B)
      _ = L B * (Matrix.of v).det := by
        change L B * (Pi.basisFun ℝ (Fin d)).det v = _
        rw [Pi.basisFun_det_apply]
  have idmat : Matrix.of (axis (d := d)) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext a b
    exact Matrix.one_eq_pi_single.symm
  rw [value M, value axis, idmat, Matrix.det_one]
  change L B * M.det = L B * 1
  rw [hM]

private theorem complex_top {d : ℕ} (L : Param d [⋀^Fin d]→L[ℝ] ℂ)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det = 1) : L M = L axis := by
  apply Complex.ext
  · exact real_top (Complex.reCLM.toLinearMap.compAlternatingMap L.toAlternatingMap) M hM
  · exact real_top (Complex.imCLM.toLinearMap.compAlternatingMap L.toAlternatingMap) M hM

/-- The slant face pulls a form back to the signed sum of its coordinate coefficients. -/
theorem upper {j : ℕ} (ω : AmbientForm (Param (j+1)) j) (x : Param (j+1)) (u : Param j) :
    ω x (fun a => fderiv ℝ (faceAffine (0 : Fin (j+2))) u (axis a)) =
      ∑ i : Fin (j+1), (-1 : ℂ)^i.val * coefficient ω i x := by
  let ℓ : Param (j+1) →L[ℝ] ℝ := ∑ i, coord i
  let F : Param (j+1) →L[ℝ] Param (j+1) [⋀^Fin j]→L[ℝ] ℂ := ℓ.smulRight (ω x)
  let T := ContinuousAlternatingMap.alternatizeUncurryFin F
  let M : Fin (j+1) → Param (j+1) := edgeFrame (0 : Fin (j+2))
  have axis_one (i : Fin (j+1)) : ℓ (axis i) = 1 := by
    change (∑ b : Fin (j+1), coord b) (axis i) = 1
    rw [sum_apply]
    exact sum_axis i
  have first : ℓ (M 0) = 1 := by
    change ℓ (edgeFrame (0 : Fin (j+2)) 0) = 1
    rw [upper_head, axis_one]
  have rest (a : Fin j) : ℓ (M a.succ) = 0 := by
    change ℓ (edgeFrame (0 : Fin (j+2)) a.succ) = 0
    rw [upper_vector, map_sub, axis_one, axis_one, sub_self]
  have on_face : T M = ω x (fun a => fderiv ℝ (faceAffine (0 : Fin (j+2))) u (axis a)) := by
    change ContinuousAlternatingMap.alternatizeUncurryFin F M = _
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
    have tail (a : Fin j) : (-1 : ℤ)^a.succ.val • F (M a.succ) (a.succ.removeNth M) = 0 := by
      change (-1 : ℤ)^a.succ.val • (ℓ (M a.succ) • ω x) (a.succ.removeNth M) = 0
      rw [rest]
      simp only [ContinuousAlternatingMap.smul_apply, zero_smul, smul_zero]
    rw [Finset.sum_eq_zero (fun a _ => tail a), add_zero]
    change (-1 : ℤ)^0 • (ℓ (M 0) • ω x) ((0 : Fin (j+1)).removeNth M) = _
    rw [pow_zero, one_smul, first, one_smul, Fin.removeNth_zero]
    apply congrArg (ω x)
    funext a
    exact (derivative_axis (0 : Fin (j+2)) u a).symm
  have on_axes : T axis = ∑ i : Fin (j+1), (-1 : ℂ)^i.val * coefficient ω i x := by
    change ContinuousAlternatingMap.alternatizeUncurryFin F axis = _
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (-1 : ℤ)^i.val • (ℓ (axis i) • ω x) (i.removeNth axis) = _
    rw [axis_one, one_smul]
    have remove_eq : i.removeNth axis = fun a => axis (i.succAbove a) := rfl
    rw [remove_eq]
    simp [zsmul_eq_mul, coefficient]
  have hM : (Matrix.of M).det = 1 := by
    change (edgeFrame (0 : Fin (j+2))).det = 1
    exact determinant (0 : Fin (j+2))
  exact on_face.symm.trans ((complex_top T (Matrix.of M) hM).trans on_axes)

end W863FacetEvaluation
