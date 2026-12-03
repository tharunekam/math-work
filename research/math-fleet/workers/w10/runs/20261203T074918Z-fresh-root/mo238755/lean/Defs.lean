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
