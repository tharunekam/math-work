import W863SimplexSlice
import W863CoordinateExterior
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The coordinate fundamental theorem of calculus on the registered standard
simplex. The upper face is the graph of the remaining barycentric coordinate,
whereas the lower face has the chosen affine coordinate equal to zero. -/

namespace W863SimplexFTC

open MeasureTheory Set
open OMA.S_wp_hodge_conjecture (Param)
open W863SimplexSlice W863CoordinateExterior
local notation "Δᵃ" => OMA.S_wp_hodge_conjecture.stdSimplex

theorem continuous_coordinate_derivative {n : ℕ} (i : Fin (n + 1))
    (f : Param (n + 1) → ℂ) (hf : ContDiff ℝ 1 f) :
    Continuous (fun z => partialDerivative f i z) :=
  (hf.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)

/-- FTC along a single nonempty coordinate fiber, including zero-length fibers. -/
theorem fiber_FTC {n : ℕ} (i : Fin (n + 1)) (f : Param (n + 1) → ℂ)
    (hf : ContDiff ℝ 1 f) (u : Param n) (hu : u ∈ Δᵃ n) :
    (∫ t in Icc 0 (height u), partialDerivative f i (i.insertNth t u)) =
      f (i.insertNth (height u) u) - f (i.insertNth 0 u) := by
  have hc : Continuous (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t u) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_insertNth i u t).continuousAt
  have hd := (continuous_coordinate_derivative i f hf).comp hc
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (height_nonneg hu)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => f (i.insertNth t u))
  · intro t _
    exact ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_insertNth i u t)
  · exact hd.intervalIntegrable 0 (height u)

/-- Integrating one partial derivative over the entire simplex leaves exactly
the upper-face value minus the lower-face value, both with n-dimensional
affine parameter measure. -/
theorem integral_coordinate_derivative {n : ℕ} (i : Fin (n + 1)) (f : Param (n + 1) → ℂ)
    (hf : ContDiff ℝ 1 f) :
    (∫ z in Δᵃ (n + 1), partialDerivative f i z) =
      ∫ u in Δᵃ n, f (i.insertNth (height u) u) - f (i.insertNth 0 u) := by
  have hi : IntegrableOn (partialDerivative f i) (Δᵃ (n + 1)) :=
    (continuous_coordinate_derivative i f hf).continuousOn.integrableOn_compact (compact_domain _)
  rw [integral_slice i _ hi]
  exact setIntegral_congr_fun (closed_domain n).measurableSet (fiber_FTC i f hf)

end W863SimplexFTC
