import Mathlib

/-! Shifted cosine identities used to test a boundary deficit against its endpoint phase. -/

open MeasureTheory

namespace W34CuspFourier

noncomputable def cosMoment (F : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ t : ℝ, F t * Real.cos (q*t)

theorem translated_kernel (q s t : ℝ) :
    Real.cos (q*t) * (1-Real.cos (s*t)) =
      Real.cos (q*t) - (Real.cos ((q+s)*t) + Real.cos ((q-s)*t))/2 := by
  rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

theorem translated_integral (F : ℝ → ℝ) (q s : ℝ)
    (h₀ : Integrable (fun t : ℝ => F t * Real.cos (q*t)))
    (h₊ : Integrable (fun t : ℝ => F t * Real.cos ((q+s)*t)))
    (h₋ : Integrable (fun t : ℝ => F t * Real.cos ((q-s)*t))) :
    (∫ t : ℝ, F t * (Real.cos (q*t) * (1-Real.cos (s*t)))) =
      cosMoment F q - (cosMoment F (q+s) + cosMoment F (q-s))/2 := by
  let f₀ := fun t : ℝ => F t * Real.cos (q*t)
  let f₊ := fun t : ℝ => F t * Real.cos ((q+s)*t)
  let f₋ := fun t : ℝ => F t * Real.cos ((q-s)*t)
  have hsum : Integrable (fun t => f₊ t + f₋ t) := h₊.add h₋
  have hhalf : Integrable (fun t => (1/2 : ℝ) * (f₊ t + f₋ t)) := hsum.const_mul _
  calc
    _ = ∫ t : ℝ, f₀ t - (1/2 : ℝ) * (f₊ t + f₋ t) := by
      apply integral_congr_ae
      filter_upwards with t
      dsimp only [f₀, f₊, f₋]
      rw [translated_kernel]
      ring
    _ = _ := by
      rw [integral_sub h₀ hhalf, integral_const_mul, integral_add h₊ h₋]
      change cosMoment F q - (1/2 : ℝ)*(cosMoment F (q+s)+cosMoment F (q-s)) = _
      ring

theorem boundary_phase (F : ℝ → ℝ) (q s : ℝ)
    (h₀ : Integrable (fun t : ℝ => F t * Real.cos (q*t)))
    (h₊ : Integrable (fun t : ℝ => F t * Real.cos ((q+s)*t)))
    (h₋ : Integrable (fun t : ℝ => F t * Real.cos ((q-s)*t)))
    (atEdge : cosMoment F q = 0) (beyond : cosMoment F (q+s) = 0) :
    (∫ t : ℝ, F t * (Real.cos (q*t) * (1-Real.cos (s*t)))) =
      -(cosMoment F (q-s))/2 := by
  rw [translated_integral F q s h₀ h₊ h₋, atEdge, beyond]
  ring

end W34CuspFourier
