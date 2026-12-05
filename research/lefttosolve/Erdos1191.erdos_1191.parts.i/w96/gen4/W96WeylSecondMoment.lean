import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! The finite second moment of Weyl averages on the circle with Haar probability measure. -/

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace W96WeylSecondMoment

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Orthogonality computes the integral over the circle of the squared modulus of a sum
of characters with pairwise distinct integer frequencies. -/
theorem integral_sq_fourier_sum {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (ha : Function.Injective a) :
    ∫ x : AddCircle T, ‖∑ i ∈ s, fourier (a i) x‖ ^ 2 ∂AddCircle.haarAddCircle =
      (s.card : ℝ) := by
  classical
  let F : C(AddCircle T, ℂ) := ∑ i ∈ s, fourier (a i)
  have hinner :
      inner ℂ (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F)
        (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F) = (s.card : ℂ) := by
    have h := ((orthonormal_fourier (hT := hT)).comp a ha).inner_sum
      (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) s
    simpa [F, map_sum, fourierLp, Function.comp_def] using h
  rw [ContinuousMap.inner_toLp] at hinner
  apply Complex.ofReal_injective
  calc
    _ = ∫ x : AddCircle T, ((‖∑ i ∈ s, fourier (a i) x‖ ^ 2 : ℝ) : ℂ)
        ∂AddCircle.haarAddCircle :=
      (integral_complex_ofReal (μ := AddCircle.haarAddCircle)
        (f := fun x : AddCircle T => ‖∑ i ∈ s, fourier (a i) x‖ ^ 2)).symm
    _ = _ := by
      simpa only [F, ContinuousMap.sum_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_natCast] using hinner

/-- On the first `N` marks of any injective integer sequence, every nonzero Weyl mode has
mean squared modulus `1 / N`. The zero-length average is interpreted using `0⁻¹ = 0`. -/
theorem integral_sq_weyl_average (a : ℕ → ℤ) (ha : Function.Injective a)
    (h : ℤ) (hh : h ≠ 0) (N : ℕ) :
    ∫ x : AddCircle T,
      ‖(N : ℝ)⁻¹ • (∑ i ∈ Finset.range N, fourier (h * a i) x)‖ ^ 2
        ∂AddCircle.haarAddCircle = (N : ℝ)⁻¹ := by
  have hinj : Function.Injective (fun i => h * a i) :=
    fun _ _ hij => ha (mul_left_cancel₀ hh hij)
  have hnonneg : 0 ≤ (N : ℝ)⁻¹ := by positivity
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg, mul_pow]
  rw [integral_const_mul, integral_sq_fourier_sum (Finset.range N) _ hinj, Finset.card_range]
  by_cases hz : N = 0
  · simp [hz]
  · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hz
    field_simp [hn]

end W96WeylSecondMoment
