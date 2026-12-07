import Mathlib

namespace E1052FixedLayers

theorem cofactor_congruence_identity (p d t : ℤ) :
    p * (d * t - 1) + p * (d + 1) = p * d * (t + 1) := by
  ring

theorem cofactor_interval (p d d₀ t : ℤ) (hp : 0 ≤ p) (hd₀ : 1 ≤ d₀)
    (hd : d₀ ≤ d) (ht : 0 ≤ t) :
    d₀ * (p * (d + 1)) * (t - 1) ≤ (d₀ + 1) * (p * (d * t - 1)) := by
  have hdt : 0 ≤ (d - d₀) * t := mul_nonneg (sub_nonneg.mpr hd) ht
  have hd₁ : 1 ≤ d := le_trans hd₀ hd
  have hprod : 0 ≤ (d₀ - 1) * (d - 1) :=
    mul_nonneg (sub_nonneg.mpr hd₀) (sub_nonneg.mpr hd₁)
  have hrem : 0 ≤ (d - d₀) * t + (d₀ * d - 1) := by
    nlinarith
  nlinarith [mul_nonneg hp hrem]

theorem dyadic_multiplier_bound (N p d d₀ t M k u : ℤ)
    (hN : N = p * (d * t - 1)) (htk : t + 1 = M * k)
    (hp : 0 ≤ p) (hd₀ : 1 ≤ d₀) (hd : d₀ ≤ d) (ht : 1 ≤ t)
    (hu : u ≤ p * (d + 1)) :
    d₀ * u * M * k ≤ (d₀ + 1) * N + 2 * d₀ * u := by
  have hd₀' : 0 ≤ d₀ := by omega
  have ht' : 0 ≤ t := by omega
  have htm : 0 ≤ t - 1 := sub_nonneg.mpr ht
  have h₁ : d₀ * u * (t - 1) ≤ d₀ * (p * (d + 1)) * (t - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hd₀') htm
  have h₂ := le_trans h₁ (cofactor_interval p d d₀ t hp hd₀ hd ht')
  rw [hN]
  calc
    d₀ * u * M * k = d₀ * u * (t - 1) + 2 * d₀ * u := by
      calc
        d₀ * u * M * k = (d₀ * u) * (M * k) := by ring
        _ = (d₀ * u) * (t + 1) := by rw [← htk]
        _ = _ := by ring
    _ ≤ (d₀ + 1) * (p * (d * t - 1)) + 2 * d₀ * u :=
      add_le_add h₂ (le_refl _)

#print axioms cofactor_congruence_identity
#print axioms cofactor_interval
#print axioms dyadic_multiplier_bound

end E1052FixedLayers
