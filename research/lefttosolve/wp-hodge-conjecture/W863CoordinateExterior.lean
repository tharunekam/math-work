import OMAStatements.S_wp_hodge_conjecture
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Coordinate coefficients of the exterior derivative in the registered simplex chart

Deleting the i-th axis leaves the other axes in increasing order. The directional
derivative of this coefficient is the ordinary derivative on the coordinate slice
obtained by inserting one real number at position i. -/

namespace W863CoordinateExterior

open OMA.S_wp_hodge_conjecture
open scoped BigOperators ContDiff

noncomputable def axis {d : ℕ} (i : Fin d) : Param d := Pi.single i (1 : ℝ)

noncomputable def coefficient {j : ℕ} (ω : AmbientForm (Param (j+1)) j)
    (i : Fin (j+1)) (x : Param (j+1)) : ℂ :=
  ω x (fun h : Fin j => axis (i.succAbove h))

noncomputable def partialDerivative {d : ℕ} (f : Param d → ℂ) (i : Fin d) (x : Param d) : ℂ :=
  fderiv ℝ f x (axis i)

theorem contDiff_coefficient {j : ℕ} {r : ℕ∞ω} {ω : AmbientForm (Param (j+1)) j}
    (hω : ContDiff ℝ r ω) (i : Fin (j+1)) : ContDiff ℝ r (coefficient ω i) :=
  (ContinuousAlternatingMap.apply ℝ (Param (j+1)) ℂ
    (fun h : Fin j => axis (i.succAbove h))).contDiff.comp hω

/-- Coordinates of dω with the sign convention of the registered boundary. -/
theorem extDeriv_coordinate {j : ℕ} (ω : AmbientForm (Param (j+1)) j) (x : Param (j+1))
    (hω : DifferentiableAt ℝ ω x) :
    extDeriv ω x axis =
      ∑ i : Fin (j+1), (-1) ^ i.val • partialDerivative (coefficient ω i) i x :=
  extDeriv_apply hω axis

/-- The same identity with the sign displayed as an ordinary complex factor. -/
theorem extDeriv_coordinate_mul {j : ℕ} (ω : AmbientForm (Param (j+1)) j) (x : Param (j+1))
    (hω : DifferentiableAt ℝ ω x) :
    extDeriv ω x axis =
      ∑ i : Fin (j+1), (-1 : ℂ) ^ i.val * partialDerivative (coefficient ω i) i x := by
  simpa [zsmul_eq_mul] using extDeriv_coordinate ω x hω

theorem hasDerivAt_insertNth {j : ℕ} (i : Fin (j+1)) (y : Param j) (t : ℝ) :
    HasDerivAt (fun u : ℝ => i.insertNth (α := fun _ => ℝ) u y) (axis i) t := by
  apply hasDerivAt_pi.mpr
  intro k
  by_cases same : k = i
  · subst k
    simpa [axis] using (hasDerivAt_id' t)
  · obtain ⟨h,rfl⟩ := Fin.exists_succAbove_eq same
    simpa [axis, Pi.single_apply, Fin.succAbove_ne] using (hasDerivAt_const (x := t) (c := y h))

theorem deriv_slice {j : ℕ} (f : Param (j+1) → ℂ) (i : Fin (j+1))
    (y : Param j) (t : ℝ) (hf : DifferentiableAt ℝ f (i.insertNth t y)) :
    deriv (fun u : ℝ => f (i.insertNth u y)) t = partialDerivative f i (i.insertNth t y) :=
  (hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertNth i y t)).deriv

/-- Evaluation on the ordered simplex axes commutes with pullback by a smooth parametrization. -/
theorem pullback_extDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {ω : AmbientForm E j} {g : Param (j+1) → E} (x : Param (j+1))
    {r : ℕ∞ω} (hω : DifferentiableAt ℝ ω (g x)) (hg : ContDiffAt ℝ r g x)
    (hr : minSmoothness ℝ 2 ≤ r) :
    extDeriv (fun u => (ω (g u)).compContinuousLinearMap (fderiv ℝ g u)) x axis =
      extDeriv ω (g x) (fun i => fderiv ℝ g x (axis i)) :=
  congrArg (fun L : Param (j+1) [⋀^Fin (j+1)]→L[ℝ] ℂ => L axis)
    (extDeriv_pullback hω hg hr)

end W863CoordinateExterior
