
/- ===== Defs.lean ===== -/
import OMAStatements.S_mo_238755

/-!
Boundary-compatible adaptation of the rank-drop construction of Jin and Kazdan.
Definitions for the full MO238755 disproof. This file makes no completion claim.
-/

noncomputable section

namespace OMA.MO238755Counterexample

open MeasureTheory Metric
open scoped ContDiff

abbrev E3 := OMA.S_mo_238755.E 3

def mk3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

def phi (q : ℝ → ℝ) (z : ℝ) : ℝ := z + q (z ^ 2)

def shear (q : ℝ → ℝ) (p : E3) : E3 :=
  mk3 (p 0) (p 1) (p 0 * p 1 + p 2 + q (1 - (p 0) ^ 2 - (p 1) ^ 2))

def harmonicMap (φ : ℝ → ℝ) (p : E3) : E3 :=
  mk3 (p 0) (p 1) (p 0 * p 1 + φ (p 2))

def metricA (φ : ℝ → ℝ) (z : ℝ) : ℝ := -(deriv (deriv φ) z) / 2

def metric (φ : ℝ → ℝ) (i j : Fin 3) (p : E3) : ℝ :=
  let a := metricA φ (p 2)
  (!![1, -a, 0; -a, 1 + a ^ 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) i j

def conductivity (φ : ℝ → ℝ) (p : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := metricA φ (p 2)
  !![1 + a ^ 2, a, 0; a, 1, 0; 0, 0, 1]

def jacobianDet (F : E3 → E3) (p : E3) : ℝ :=
  LinearMap.det ((fderiv ℝ F p : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)

end OMA.MO238755Counterexample

/- ===== Profile.lean ===== -/

noncomputable section

namespace OMA.MO238755Counterexample

open scoped ContDiff

/-- Smoothly extend the negative square root from the required positive interval. -/
theorem exists_profile :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧
      ∀ u ∈ Set.Ioo (1 / 16 : ℝ) (1 / 4 : ℝ), q u = -Real.sqrt u := by
  let rad : ℝ → ℝ := fun u =>
    1 / 32 + (u - 1 / 32) * Real.smoothTransition (32 * u - 1)
  have hs : ContDiff ℝ ∞ rad := by
    dsimp only [rad]
    fun_prop
  have hp (u : ℝ) : 0 < rad u := by
    dsimp only [rad]
    by_cases hu : u ≤ 1 / 32
    · rw [Real.smoothTransition.zero_of_nonpos (show 32 * u - 1 ≤ 0 by linarith)]
      norm_num
    · exact add_pos_of_pos_of_nonneg (by norm_num)
        (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
  refine ⟨fun u => -Real.sqrt (rad u), (hs.sqrt (fun u => (hp u).ne')).neg, ?_⟩
  intro u hu
  have ha : 1 / 16 < u := hu.1
  have hr : rad u = u := by
    dsimp only [rad]
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 32 * u - 1 by linarith)]
    ring
  rw [hr]

theorem contDiff_phi (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (phi q) := by
  unfold phi
  exact contDiff_id.add (hq.comp (contDiff_id.pow 2))

end OMA.MO238755Counterexample

/- ===== Geometry.lean ===== -/

noncomputable section

namespace OMA.MO238755Counterexample

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

theorem shear_smooth {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (shear q) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun p : E3 => p i) := contDiff_piLp_apply 2
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact ((((hc 0).mul (hc 1)).add (hc 2)).add
      (hq.comp ((contDiff_const.sub ((hc 0).pow 2)).sub ((hc 1).pow 2))))

theorem boundary_agreement (q : ℝ → ℝ) {p : E3} (hp : p ∈ sphere (0 : E3) 1) :
    harmonicMap (phi q) p = shear q p := by
  have hn : ‖p‖ = 1 := by simpa [Metric.mem_sphere] using hp
  have hsq := EuclideanSpace.real_norm_sq_eq p
  rw [hn, Fin.sum_univ_three] at hsq
  have hz : 1 - (p 0)^2 - (p 1)^2 = (p 2)^2 := by nlinarith
  simp [harmonicMap, shear, phi, hz, add_assoc]

private theorem geometry_coordinate_derivative {F : E3 → E3} {p : E3}
    (hF : DifferentiableAt ℝ F p) (i : Fin 3) (v : E3) :
    fderiv ℝ (fun y => F y i) p v = (fderiv ℝ F p v) i := by
  exact congrArg (fun L : E3 →L[ℝ] ℝ => L v)
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp p hF.hasFDerivAt).fderiv

private theorem geometry_det_last {F : E3 → E3} {p : E3}
    (hF : DifferentiableAt ℝ F p)
    (hx : (fun x => F x 0) = (fun x : E3 => x 0))
    (hy : (fun x => F x 1) = (fun x : E3 => x 1)) :
    jacobianDet F p = fderiv ℝ (fun x => F x 2) p (EuclideanSpace.single 2 1) := by
  have firstRow (v : E3) : (fderiv ℝ F p v) 0 = v 0 := by
    rw [← geometry_coordinate_derivative hF, hx, (PiLp.hasFDerivAt_apply 2 p 0).fderiv]
    rfl
  have secondRow (v : E3) : (fderiv ℝ F p v) 1 = v 1 := by
    rw [← geometry_coordinate_derivative hF, hy, (PiLp.hasFDerivAt_apply 2 p 1).fderiv]
    rfl
  rw [geometry_coordinate_derivative hF, jacobianDet,
    ← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 3)), Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, firstRow, secondRow, PiLp.single_apply]

private theorem geometry_vertical_derivative {g : E3 → ℝ} {p : E3}
    (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun r : ℝ => g (p + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      (fderiv ℝ g p (EuclideanSpace.single 2 1)) 0 := by
  let v : E3 := EuclideanSpace.single 2 1
  have hline : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  have hg' : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • v) := by
    simpa using hg.hasFDerivAt
  exact hg'.comp_hasDerivAt 0 hline

end OMA.MO238755Counterexample

#check OMA.MO238755Counterexample.exists_profile
#print axioms OMA.MO238755Counterexample.exists_profile

#check OMA.MO238755Counterexample.contDiff_phi
#print axioms OMA.MO238755Counterexample.contDiff_phi

#check OMA.MO238755Counterexample.shear_smooth
#print axioms OMA.MO238755Counterexample.shear_smooth

#check OMA.MO238755Counterexample.boundary_agreement
#print axioms OMA.MO238755Counterexample.boundary_agreement
