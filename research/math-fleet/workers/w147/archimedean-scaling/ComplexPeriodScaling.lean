/-
The private polynomial identity is adapted from the Tau Ceti contributors,
Copyright (c) 2026 The Tau Ceti contributors, Apache License 2.0.
Source: TauCeti/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Basic.lean
at 4d3f3c89a8fc2a8aff0ea481b5e733c0ee0984cc, eval_variableChange_Ψ₂Sq.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BSDResearch.ComplexPeriod

open MeasureTheory WeierstrassCurve Polynomial

/-- Area measure scales by the inverse real determinant under multiplication by a complex scalar. -/
theorem integral_mul_complex (f : ℂ → ℝ) {a : ℂ} (ha : a ≠ 0) :
    (∫ z : ℂ, f (a * z)) = (‖a‖ ^ 2)⁻¹ * ∫ z : ℂ, f z := by
  have hdet : LinearMap.det (Algebra.lmul ℝ ℂ a) = ‖a‖ ^ 2 := by
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hpos : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) 2
  have hmap : Measure.map (fun z : ℂ ↦ a * z) volume =
      ENNReal.ofReal ((‖a‖ ^ 2)⁻¹) • volume := by
    change Measure.map (Algebra.lmul ℝ ℂ a) volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by simpa only [hdet] using hpos.ne'),
      hdet, abs_of_pos (inv_pos.mpr hpos)]
  rw [← (measurableEmbedding_mulLeft₀ ha).integral_map, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul]

private theorem polynomial_variableChange (W : WeierstrassCurve ℂ) (C : VariableChange ℂ) (x : ℂ) :
    (C • W).Ψ₂Sq.eval x = ((↑C.u : ℂ)⁻¹) ^ 6 * W.Ψ₂Sq.eval ((C.u : ℂ) ^ 2 * x + C.r) := by
  rw [← Units.val_inv_eq_inv_val]
  conv_lhs => rw [← (C.u ^ 2).inv_mul_cancel_left x]
  simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_C, eval_X, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, ← inv_pow, Units.val_pow_eq_pow_val]
  ring

/-- The factor in the registered BSD period at a complex place scales by the squared absolute
value of the change of invariant differential. -/
theorem complex_period_variableChange (W : WeierstrassCurve ℂ) (C : VariableChange ℂ) :
    (4 * ∫ z : ℂ, ‖(C • W).Ψ₂Sq.eval z‖⁻¹) =
    ‖(C.u : ℂ)‖ ^ 2 * (4 * ∫ z : ℂ, ‖W.Ψ₂Sq.eval z‖⁻¹) := by
  let f : ℂ → ℝ := fun z ↦ ‖W.Ψ₂Sq.eval z‖⁻¹
  have hu : 0 < ‖(C.u : ℂ)‖ := norm_pos_iff.mpr C.u.ne_zero
  have hpt (z : ℂ) : ‖(C • W).Ψ₂Sq.eval z‖⁻¹ =
      ‖(C.u : ℂ)‖ ^ 6 * f ((C.u : ℂ) ^ 2 * z + C.r) := by
    simp [polynomial_variableChange, f, norm_mul, norm_pow, norm_inv, inv_pow, mul_comm]
  simp_rw [hpt]
  rw [integral_const_mul, integral_mul_complex (fun y ↦ f (y + C.r)) (pow_ne_zero 2 C.u.ne_zero),
    integral_add_right_eq_self, norm_pow]
  change 4 * (‖(C.u : ℂ)‖ ^ 6 * (((‖(C.u : ℂ)‖ ^ 2) ^ 2)⁻¹ * ∫ z : ℂ, f z)) =
    ‖(C.u : ℂ)‖ ^ 2 * (4 * ∫ z : ℂ, f z)
  field_simp [hu.ne'] <;> ring

end BSDResearch.ComplexPeriod

#print axioms BSDResearch.ComplexPeriod.integral_mul_complex
#print axioms BSDResearch.ComplexPeriod.complex_period_variableChange
