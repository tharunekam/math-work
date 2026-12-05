import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

namespace BSDResearch.ComplexPeriod

open MeasureTheory WeierstrassCurve Polynomial
open scoped ComplexConjugate

/-- The two choices of complex embedding representing the same infinite place yield
the same integral in the registered BSD period, including its factor of four. -/
theorem complex_period_conjugate (W : WeierstrassCurve ℂ) :
    (4 * ∫ z : ℂ, ‖(W.map Complex.conjAe.toRingHom).Ψ₂Sq.eval z‖⁻¹) =
    (4 * ∫ z : ℂ, ‖W.Ψ₂Sq.eval z‖⁻¹) := by
  congr 1
  let f : ℂ → ℝ := fun z ↦ ‖(W.map Complex.conjAe.toRingHom).Ψ₂Sq.eval z‖⁻¹
  have hlebesgue : (∫ z : ℂ, f (Complex.conjLIE z)) = ∫ z : ℂ, f z :=
    Complex.conjLIE.measurePreserving.integral_comp
      Complex.conjLIE.toHomeomorph.measurableEmbedding f
  change (∫ z : ℂ, f z) = ∫ z : ℂ, ‖W.Ψ₂Sq.eval z‖⁻¹
  rw [← hlebesgue]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change ‖(W.map Complex.conjAe.toRingHom).Ψ₂Sq.eval (Complex.conjAe.toRingHom z)‖⁻¹ = _
  rw [map_Ψ₂Sq, Polynomial.eval_map_apply]
  change ‖conj (W.Ψ₂Sq.eval z)‖⁻¹ = _
  rw [Complex.norm_conj]

/-- The complex factor of the BSD period descends from an individual embedding
to the infinite place that it represents. -/
theorem complex_period_embedding_independent {K : Type*} [Field K]
    (E : WeierstrassCurve K) {φ ψ : K →+* ℂ}
    (h : NumberField.InfinitePlace.mk φ = NumberField.InfinitePlace.mk ψ) :
    (4 * ∫ z : ℂ, ‖(E.map φ).Ψ₂Sq.eval z‖⁻¹) =
    (4 * ∫ z : ℂ, ‖(E.map ψ).Ψ₂Sq.eval z‖⁻¹) := by
  rcases NumberField.InfinitePlace.mk_eq_iff.mp h with heq | heq
  · rw [heq]
  · have herr : NumberField.ComplexEmbedding.conjugate φ = Complex.conjAe.toRingHom.comp φ := by
      ext x
      rfl
    rw [← heq, herr, ← WeierstrassCurve.map_map]
    exact (complex_period_conjugate (E.map φ)).symm

end BSDResearch.ComplexPeriod

#print axioms BSDResearch.ComplexPeriod.complex_period_conjugate

#print axioms BSDResearch.ComplexPeriod.complex_period_embedding_independent
