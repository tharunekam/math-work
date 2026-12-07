import Mathlib

namespace MathFleet.W28.PrimeRatios

/-- Two integer residuals inside the same one-sided lattice cell have zero integer displacement. -/
theorem small_real_integral_displacement
    {x u v : ℝ} {z : ℤ} (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u < x) (hv' : v < x) (h : x * (z : ℝ) = u - v) : z = 0 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have iz : z ≤ -1 := by omega
    have rz : (z : ℝ) ≤ -1 := by exact_mod_cast iz
    have hm := mul_le_mul_of_nonneg_left rz (le_of_lt hx)
    nlinarith
  · have iz : 1 ≤ z := by omega
    have rz : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast iz
    have hm := mul_le_mul_of_nonneg_left rz (le_of_lt hx)
    nlinarith

/-- The integer cross product behind separation of two true totient numerators
`n₁ = t d₁` and `n₂ = r t d₂`. For dyadic exponents, take `r = 2^k`. -/
theorem two_scale_totient_residual_cross_eq
    (x t e₁ e₂ : ℝ) (d₁ d₂ m₁ m₂ r : ℤ)
    (hx : 0 < x)
    (h₁ : e₁ + x * (m₁ : ℝ) = t * (d₁ : ℝ))
    (h₂ : e₂ + x * (m₂ : ℝ) = (r : ℝ) * t * (d₂ : ℝ))
    (hu : 0 ≤ (r : ℝ) * (d₂ : ℝ) * e₁)
    (hv : 0 ≤ (d₁ : ℝ) * e₂)
    (hu' : (r : ℝ) * (d₂ : ℝ) * e₁ < x)
    (hv' : (d₁ : ℝ) * e₂ < x) : d₁ * m₂ = r * d₂ * m₁ := by
  have hc : x * (((d₁ * m₂ - r * d₂ * m₁ : ℤ) : ℝ)) =
      (r : ℝ) * (d₂ : ℝ) * e₁ - (d₁ : ℝ) * e₂ := by
    push_cast
    linear_combination (d₁ : ℝ) * h₂ - (r : ℝ) * (d₂ : ℝ) * h₁
  have hz := small_real_integral_displacement hx hu hv hu' hv' hc
  exact sub_eq_zero.mp hz


/-- Application to actual natural totients. The previous displacement lemma forces
the Euler ratios to agree whenever both cross-scaled one-sided errors are small. -/
theorem actual_totient_cross_product_of_scaled_errors
    (x : ℝ) (m₁ m₂ d₁ d₂ n r : ℕ) (hx : 0 < x)
    (h₁ : Nat.totient m₁ = n * d₁) (h₂ : Nat.totient m₂ = r * n * d₂)
    (hu : 0 ≤ (r : ℝ) * (d₂ : ℝ) * ((Nat.totient m₁ : ℝ) - x * (m₁ : ℝ)))
    (hv : 0 ≤ (d₁ : ℝ) * ((Nat.totient m₂ : ℝ) - x * (m₂ : ℝ)))
    (hu' : (r : ℝ) * (d₂ : ℝ) * ((Nat.totient m₁ : ℝ) - x * (m₁ : ℝ)) < x)
    (hv' : (d₁ : ℝ) * ((Nat.totient m₂ : ℝ) - x * (m₂ : ℝ)) < x) :
    Nat.totient m₁ * m₂ = Nat.totient m₂ * m₁ := by
  let e₁ : ℝ := (Nat.totient m₁ : ℝ) - x * (m₁ : ℝ)
  let e₂ : ℝ := (Nat.totient m₂ : ℝ) - x * (m₂ : ℝ)
  have he₁ : e₁ + x * (m₁ : ℝ) = (n : ℝ) * (d₁ : ℝ) := by
    dsimp [e₁]
    rw [h₁]
    push_cast <;> ring
  have he₂ : e₂ + x * (m₂ : ℝ) = (r : ℝ) * (n : ℝ) * (d₂ : ℝ) := by
    dsimp [e₂]
    rw [h₂]
    push_cast <;> ring
  have hz : (d₁ : ℤ) * (m₂ : ℤ) = (r : ℤ) * (d₂ : ℤ) * (m₁ : ℤ) :=
    two_scale_totient_residual_cross_eq x (n : ℝ) e₁ e₂
      (d₁ : ℤ) (d₂ : ℤ) (m₁ : ℤ) (m₂ : ℤ) (r : ℤ) hx
      (by simpa using he₁) (by simpa using he₂)
      (by simpa [e₁] using hu) (by simpa [e₂] using hv)
      (by simpa [e₁] using hu') (by simpa [e₂] using hv')
  have hnat : d₁ * m₂ = r * d₂ * m₁ := by exact_mod_cast hz
  rw [h₁, h₂]
  calc
    n * d₁ * m₂ = n * (d₁ * m₂) := by ac_rfl
    _ = n * (r * d₂ * m₁) := by rw [hnat]
    _ = r * n * d₂ * m₁ := by ac_rfl

end MathFleet.W28.PrimeRatios
