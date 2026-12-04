import Mathlib

namespace FleetFixedPointKnapsack

theorem fixed_point_base (S B : ℕ) (positive : 0 < S) (base : S ≤ B) :
    (1 : ℚ) ≤ (B : ℚ) / S := by
  have hs : (0 : ℚ) < S := by exact_mod_cast positive
  apply (le_div_iff₀ hs).mpr
  have hb : (S : ℚ) ≤ B := by exact_mod_cast base
  simpa using hb

/-- Integer certificate transitions remain valid after dividing both prices and
    bounds by the common scale. No floating-point arithmetic is involved. -/
theorem fixed_point_transition (S C X Y : ℕ) (positive : 0 < S)
    (transition : C * X ≤ S * Y) :
    ((C : ℚ) / S) * ((X : ℚ) / S) ≤ (Y : ℚ) / S := by
  have hs : (0 : ℚ) < S := by exact_mod_cast positive
  have hs0 : (S : ℚ) ≠ 0 := ne_of_gt hs
  have bound : (C : ℚ) * X ≤ (S : ℚ) * Y := by exact_mod_cast transition
  calc
    ((C : ℚ) / S) * ((X : ℚ) / S) =
        ((C : ℚ) * X) / ((S : ℚ) * S) := by ring
    _ ≤ ((S : ℚ) * Y) / ((S : ℚ) * S) :=
      div_le_div_of_nonneg_right bound (by positivity)
    _ = (Y : ℚ) / S := by field_simp

/-- A cross-multiplied integer test certifies an upper-rounded rational price. -/
theorem fixed_point_price (S numerator denominator C : ℕ)
    (positive : 0 < S) (denominator_positive : 0 < denominator)
    (coverage : S * numerator ≤ C * denominator) :
    (numerator : ℚ) / denominator ≤ (C : ℚ) / S := by
  have hs : (0 : ℚ) < S := by exact_mod_cast positive
  have hd : (0 : ℚ) < denominator := by exact_mod_cast denominator_positive
  apply (div_le_div_iff₀ hd hs).mpr
  have bound : (S : ℚ) * numerator ≤ (C : ℚ) * denominator := by exact_mod_cast coverage
  simpa only [mul_comm] using bound

theorem certificate_scaling (D0 S : ℕ) (C B : ℕ → ℕ) (positive : 0 < S)
    (base : ∀ e : ℕ, e ∣ D0 → S ≤ B e)
    (transition : ∀ e : ℕ, e ∣ D0 → ∀ d : ℕ,
      1 < d → d ∣ e → C d * B (e / d) ≤ S * B e) :
    (∀ e : ℕ, e ∣ D0 → (1 : ℚ) ≤ (B e : ℚ) / S) ∧
      (∀ e : ℕ, e ∣ D0 → ∀ d : ℕ, 1 < d → d ∣ e →
        ((C d : ℚ) / S) * ((B (e / d) : ℚ) / S) ≤ (B e : ℚ) / S) := by
  constructor
  · intro e he
    exact fixed_point_base S (B e) positive (base e he)
  · intro e he d hd de
    exact fixed_point_transition S (C d) (B (e / d)) (B e) positive
      (transition e he d hd de)

end FleetFixedPointKnapsack
