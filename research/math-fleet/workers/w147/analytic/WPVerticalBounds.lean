import WPReciprocal

/-!
Uniform vertical bounds for the elliptic Dirichlet series attached to any number field.
The absolute masses below use the previously verified Hasse bound for the curve coefficients
and WPReciprocal's inverse Euler product.
-/

namespace WPVerticalBounds

open Filter

noncomputable def absoluteMass (a : ℕ → ℂ) (σ : ℝ) : ℝ :=
  ∑' n, ‖LSeries.term a (σ : ℂ) n‖

theorem norm_le_absoluteMass (a : ℕ → ℂ) {σ : ℝ} (ha : LSeriesSummable a (σ : ℂ))
    {s : ℂ} (hs : σ ≤ s.re) : ‖LSeries a s‖ ≤ absoluteMass a σ := by
  have hs' : (σ : ℂ).re ≤ s.re := hs
  have hb : LSeriesSummable a s := ha.of_re_le_re hs'
  calc
    ‖LSeries a s‖ ≤ ∑' n, ‖LSeries.term a s n‖ := norm_tsum_le_tsum_norm hb.norm
    _ ≤ absoluteMass a σ :=
      hb.norm.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re a hs') ha.norm

variable {K : Type*} [Field K] [NumberField K]

/-- Explicit strictly positive lower and finite upper bounds, uniform in both
real and imaginary coordinates throughout the closed half-plane Re(s) ≥ σ. -/
theorem uniform_bounds (E : WeierstrassCurve K) {σ : ℝ} (hσ : 3/2 < σ) :
    0 < absoluteMass ((↑) ∘ WPReciprocal.inverseCoefficients E) σ ∧
    ∀ s : ℂ, σ ≤ s.re →
      (absoluteMass ((↑) ∘ WPReciprocal.inverseCoefficients E) σ)⁻¹ ≤ ‖E.LSeries s‖ ∧
      ‖E.LSeries s‖ ≤ absoluteMass ((↑) ∘ E.LFunction) σ := by
  let g : ℕ → ℂ := (↑) ∘ WPReciprocal.inverseCoefficients E
  have hg : LSeriesSummable g (σ : ℂ) := WPReciprocal.inverse_summable E hσ
  have hf := BSDResearch.LSeriesSummable_of_three_halves_lt_re E (s := (σ : ℂ)) hσ
  have hnonzero : LSeries g (σ : ℂ) ≠ 0 := by
    intro hz
    have hm : E.LSeries (σ : ℂ) * LSeries g (σ : ℂ) = 1 := WPReciprocal.LSeries_mul_inverse E hσ
    simpa [hz] using hm
  have hpos : 0 < absoluteMass g σ :=
    (norm_pos_iff.mpr hnonzero).trans_le (norm_le_absoluteMass g hg (s := (σ : ℂ)) le_rfl)
  refine ⟨hpos, fun s hs ↦ ⟨(inv_le_iff_one_le_mul₀ hpos).2 ?_, norm_le_absoluteMass _ hf hs⟩⟩
  have hm : ‖E.LSeries s‖ * ‖LSeries g s‖ = 1 := by
    simpa only [norm_mul, norm_one] using
      congrArg (fun z : ℂ ↦ ‖z‖) (WPReciprocal.LSeries_mul_inverse E (hσ.trans_le hs))
  rw [← hm]
  exact mul_le_mul_of_nonneg_left (norm_le_absoluteMass g hg hs) (norm_nonneg _)

end WPVerticalBounds

#print axioms WPVerticalBounds.norm_le_absoluteMass
#print axioms WPVerticalBounds.uniform_bounds
