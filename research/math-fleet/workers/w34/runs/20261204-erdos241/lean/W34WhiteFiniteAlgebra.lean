import Mathlib

/-! # Optimizing the integer smoothing length in the finite B₃ estimate -/

namespace W34WhiteFiniteAlgebra

theorem optimal_window {x k γ : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k)
    (count : ∀ u : ℕ, 1 ≤ u →
      γ * k^3 * u ≤ 2 * (x^6 + u) * ((u : ℝ) + k^2)) :
    γ * k^3 ≤ 2 * (x^3 + k)^2 + 2 := by
  let u : ℕ := ⌊k * x^3⌋₊ + 1
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hur : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hdiff₀ : 0 ≤ (u : ℝ) - k * x^3 := by
    have h := Nat.lt_floor_add_one (k * x^3)
    dsimp [u]
    push_cast
    linarith
  have hdiff₁ : (u : ℝ) - k * x^3 ≤ 1 := by
    have h := Nat.floor_le (show 0 ≤ k * x^3 by positivity)
    dsimp [u]
    push_cast
    linarith
  have hsq : ((u : ℝ) - k * x^3)^2 ≤ 1 := by
    have h := mul_nonneg hdiff₀ (sub_nonneg.mpr hdiff₁)
    nlinarith only [h, hdiff₁]
  apply le_of_mul_le_mul_right (a := (u : ℝ)) _ (by linarith : 0 < (u : ℝ))
  nlinarith only [count u hu, hsq, hur]

theorem cubic_envelope {x k : ℝ} (hx : 0 ≤ x)
    (h : (0.574636449933 : ℝ) * k^3 ≤ 2 * (x^3 + k)^2 + 2) :
    k ≤ 1.515464 * x^2 + 1.53109 * x + 4 := by
  let g : ℝ := 0.574636449933
  let p : ℝ := 1.515464 * x^2 + 1.53109 * x + 4
  have h₀ : 0 < g * p^3 - 2 * (x^3 + p)^2 - 2 := by
    dsimp [g, p]
    ring_nf <;> positivity
  have h₁ : 0 ≤ 3 * g * p^2 - 4 * (x^3 + p) := by
    dsimp [g, p]
    ring_nf <;> positivity
  have h₂ : 0 ≤ 3 * g * p - 2 := by
    dsimp [g, p]
    ring_nf <;> positivity
  change k ≤ p
  by_contra! hh
  let d := k - p
  have hd : 0 ≤ d := sub_nonneg.mpr hh.le
  have hk : k = p + d := by dsimp [d]; ring
  change g * k^3 ≤ _ at h
  rw [hk] at h
  nlinarith only [h, h₀, mul_nonneg hd h₁, mul_nonneg (sq_nonneg d) h₂,
    mul_nonneg (show 0 ≤ g by norm_num [g]) (pow_nonneg hd 3)]

end W34WhiteFiniteAlgebra
