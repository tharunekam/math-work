import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory ProbabilityTheory
namespace W24.OrderedGaps

/-- A coordinate and a remainder increasing in that coordinate have nonnegative
covariance when the other coordinates have an independent product law. -/
theorem coordinate_covariance {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (F : ℝ → T → ℝ) (hmono : ∀ z, Monotone (fun x => F x z))
    (hX : MemLp X 2 μ) (hR : MemLp (fun p : Ω × T => F (X p.1) p.2) 2 (μ.prod ν))
    (hcut : Integrable (fun z => F (∫ x, X x ∂μ) z) ν) :
    0 ≤ covariance (fun p : Ω × T => X p.1) (fun p => F (X p.1) p.2) (μ.prod ν) := by
  let A : ℝ := ∫ x, X x ∂μ
  let B : ℝ := ∫ p : Ω × T, F (X p.1) p.2 ∂μ.prod ν
  have hmean : (∫ p : Ω × T, X p.1 ∂μ.prod ν) = A := by
    have h := integral_prod_mul (μ := μ) (ν := ν) X (fun _ : T => (1 : ℝ))
    simpa [A] using h
  have hcenter : (∫ x, (X x - A) ∂μ) = 0 := by
    rw [integral_sub (hX.integrable (by simp)) (integrable_const A)]
    simp [A]
  have hx0 : Integrable (fun x => X x - A) μ :=
    (hX.integrable (by simp)).sub (integrable_const A)
  have hy0 : Integrable (fun z => B - F A z) ν := (integrable_const B).sub hcut
  have hcross :
      (∫ p : Ω × T, (X p.1 - A)*(B - F A p.2) ∂μ.prod ν) = 0 := by
    have fact := integral_prod_mul (μ := μ) (ν := ν) (fun x => X x - A) (fun z => B - F A z)
    simpa only [hcenter, zero_mul] using fact
  have hmain : Integrable (fun p : Ω × T => (X p.1 - A)*(F (X p.1) p.2 - B))
      (μ.prod ν) :=
    ((hX.comp_fst ν).sub (memLp_const A)).integrable_mul (hR.sub (memLp_const B))
  have hpositive : ∀ p : Ω × T, 0 ≤ (X p.1 - A)*(F (X p.1) p.2 - F A p.2) := by
    intro p
    rcases le_total A (X p.1) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hmono p.2 h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hmono p.2 h))
  rw [covariance, hmean]
  change 0 ≤ ∫ p : Ω × T, (X p.1 - A)*(F (X p.1) p.2 - B) ∂μ.prod ν
  calc
    0 ≤ ∫ p : Ω × T, (X p.1 - A)*(F (X p.1) p.2 - F A p.2) ∂μ.prod ν :=
      integral_nonneg hpositive
    _ = ∫ p : Ω × T, (X p.1 - A)*(F (X p.1) p.2 - B) +
        (X p.1 - A)*(B - F A p.2) ∂μ.prod ν := by
      congr 1
      funext p
      ring
    _ = _ := by rw [integral_add hmain (hx0.mul_prod hy0), hcross, add_zero]

theorem variance_add_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X R : Ω → ℝ} (hX : MemLp X 2 μ) (hR : MemLp R 2 μ)
    (hcov : 0 ≤ covariance X R μ) : variance X μ ≤ variance (X+R) μ := by
  rw [variance_add hX hR]
  linarith [variance_nonneg R μ]

#print axioms coordinate_covariance
#print axioms variance_add_lower
end W24.OrderedGaps
