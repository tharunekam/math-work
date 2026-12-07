import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

namespace W9061591.WilsonVariation

open MeasureTheory
open scoped ENNReal

/-- Applying a two-sided probability comparison to an event and its complement gives the sharp bound. -/
theorem four_bounds {a b K : ℝ} (one : 1 ≤ K)
    (ab : a ≤ K*b) (ba : b ≤ K*a) (ac : 1-a ≤ K*(1-b)) (bc : 1-b ≤ K*(1-a)) :
    |a-b| ≤ (K-1)/(K+1) := by
  have pos : 0 < K+1 := by linarith
  apply abs_le.mpr
  constructor
  · rw [← neg_div]
    apply (div_le_iff₀ pos).mpr
    nlinarith only [ba,ac]
  · apply (le_div_iff₀ pos).mpr
    nlinarith only [ab,bc]

theorem test_comparison_events {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (K : ℝ≥0∞) (finite : K ≠ ⊤)
    (one : 1 ≤ K.toReal) (compare : ∀ (F : X → ℝ≥0∞), Measurable F →
      (∫⁻ x, F x ∂μ) ≤ K*(∫⁻ x, F x ∂ν) ∧ (∫⁻ x, F x ∂ν) ≤ K*(∫⁻ x, F x ∂μ))
    (s : Set X) (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ (K.toReal-1)/(K.toReal+1) := by
  have event (t : Set X) (mt : MeasurableSet t) : μ.real t ≤ K.toReal*ν.real t ∧ ν.real t ≤ K.toReal*μ.real t := by
    let F := t.indicator (fun _ : X => (1:ℝ≥0∞))
    have value (ρ : Measure X) : (∫⁻ x, F x ∂ρ) = ρ t := by
      change (∫⁻ x, t.indicator (fun _ : X => (1:ℝ≥0∞)) x ∂ρ) = ρ t
      rw [lintegral_indicator mt]
      simp
    have raw := compare F (measurable_const.indicator mt)
    rw [value μ,value ν] at raw
    have cv {a b : ℝ≥0∞} (hb : b ≠ ⊤) (h : a ≤ K*b) : a.toReal ≤ K.toReal*b.toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top finite hb) h
    exact ⟨cv (measure_ne_top ν t) raw.1,cv (measure_ne_top μ t) raw.2⟩
  have base := event s hs
  have comp := event sᶜ hs.compl
  rw [probReal_compl_eq_one_sub hs,probReal_compl_eq_one_sub hs] at comp
  exact four_bounds one base.1 base.2 comp.1 comp.2

end W9061591.WilsonVariation
