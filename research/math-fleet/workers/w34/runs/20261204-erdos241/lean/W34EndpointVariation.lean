import W34MellinCauchy

/-! The two real-line losses in the first variation for contracted endpoint jitter. -/

noncomputable section

open MeasureTheory
open W34MellinCauchy

namespace W34EndpointVariation

def energy (G : ℝ → ℝ) : ℝ := ∫ t : ℝ, G t ^ 4

def mask (t : ℝ) : ℝ := |Real.cos (Real.pi * t)|

def moment (G : ℝ → ℝ) (h : ℝ) : ℝ := ∫ t : ℝ, G t ^ 4 * mask (h * t)

def loss (G : ℝ → ℝ) (h : ℝ) : ℝ := ∫ t : ℝ, G t ^ 4 * endpointLoss (h * t)

theorem mask_nonneg (t : ℝ) : 0 ≤ mask t := abs_nonneg _

theorem mask_le_one (t : ℝ) : mask t ≤ 1 :=
  abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem moment_integrable (G : ℝ → ℝ) (hG : Continuous G)
    (hi : Integrable fun t : ℝ => G t ^ 4) (h : ℝ) :
    Integrable (fun t : ℝ => G t ^ 4 * mask (h * t)) := by
  apply hi.mono'
  · apply Continuous.aestronglyMeasurable
    unfold mask
    fun_prop
  · apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (mask_nonneg _))]
    exact mul_le_of_le_one_right (by positivity) (mask_le_one _)

theorem loss_eq_sub (G : ℝ → ℝ) (hG : Continuous G)
    (hi : Integrable fun t : ℝ => G t ^ 4) (h : ℝ) :
    loss G h = energy G - moment G h := by
  unfold loss energy moment
  rw [← integral_sub hi (moment_integrable G hG hi h)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by unfold endpointLoss mask; ring)

theorem quartic_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * (a ^ 3 * b) ≤ 3 * a ^ 4 + b ^ 4 := by
  have hp : 0 ≤ (b-a)^2 * (b^2+2*a*b+3*a^2) := by positivity
  nlinarith only [hp]

theorem scaled_first_variation (G : ℝ → ℝ) (hG : Continuous G) (hn : ∀ t, 0 ≤ G t)
    (hi : Integrable fun t : ℝ => G t ^ 4) {s : ℝ} (hs : 0 < s) (h : ℝ)
    (hvar : energy G ≤ ∫ t : ℝ, G t ^ 3 * G (s*t) * mask (h * (s*t))) :
    3 * loss G (h*s) + s⁻¹ * loss G h ≤ (s⁻¹-1) * energy G := by
  let P : ℝ → ℝ := fun t => G t ^ 4 * mask ((h*s)*t)
  let Q : ℝ → ℝ := fun t => G (s*t) ^ 4 * mask (h*(s*t))
  let V : ℝ → ℝ := fun t => G t ^ 3 * G (s*t) * mask (h*(s*t))
  have hpi : Integrable P := moment_integrable G hG hi (h*s)
  have hqi : Integrable Q := (moment_integrable G hG hi h).comp_mul_left' hs.ne'
  have hPQ (t : ℝ) : 4 * V t ≤ 3 * P t + Q t := by
    dsimp [P, Q, V]
    rw [mul_assoc h s t]
    nlinarith only [mul_nonneg (mask_nonneg (h*(s*t)))
      (sub_nonneg.mpr (quartic_young (hn t) (hn (s*t))))]
  have hvi : Integrable V := by
    apply ((hpi.const_mul 3).add hqi).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp [V]
      unfold mask
      fun_prop
    · apply Filter.Eventually.of_forall
      intro t
      have hvp : 0 ≤ V t := mul_nonneg (mul_nonneg (pow_nonneg (hn t) _) (hn _)) (mask_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hvp]
      change V t ≤ 3 * P t + Q t
      linarith [hPQ t]
  have hineq := integral_mono (hvi.const_mul 4) ((hpi.const_mul 3).add hqi) hPQ
  change (∫ t : ℝ, 4 * V t) ≤ ∫ t : ℝ, 3 * P t + Q t at hineq
  rw [integral_const_mul, integral_add (hpi.const_mul 3) hqi, integral_const_mul] at hineq
  have hQs : (∫ t : ℝ, Q t) = s⁻¹ * moment G h := by
    simpa only [Q, moment, abs_of_pos (inv_pos.mpr hs), smul_eq_mul] using
      Measure.integral_comp_mul_left (fun t : ℝ => G t ^ 4 * mask (h*t)) s
  rw [hQs] at hineq
  change 4 * (∫ t : ℝ, V t) ≤ 3 * moment G (h*s) + s⁻¹ * moment G h at hineq
  change energy G ≤ ∫ t : ℝ, V t at hvar
  rw [loss_eq_sub G hG hi, loss_eq_sub G hG hi]
  linarith

theorem endpoint_loss_budget (G : ℝ → ℝ) (hG : Continuous G) (hn : ∀ t, 0 ≤ G t)
    (hi : Integrable fun t : ℝ => G t ^ 4) {h : ℝ} (hh : 0 < h)
    (hvar : energy G ≤ ∫ t : ℝ,
      G t ^ 3 * G ((1+h)⁻¹*t) * mask (h*((1+h)⁻¹*t))) :
    3 * loss G (h/(1+h)) + (1+h) * loss G h ≤ h * energy G := by
  have hs : 0 < (1+h)⁻¹ := by positivity
  have he := scaled_first_variation G hG hn hi hs h hvar
  simpa only [div_eq_mul_inv, inv_inv, add_sub_cancel_left] using he

end W34EndpointVariation
