import Mathlib

/-!
The recentering calculation for the exterior pencils in the moving stripe.
Here `q * u = 1 + h * v` expresses the Bézout choice with nonnegative
coefficients. Multiplying the exponent by `q * u` kills its high part and
preserves its low character. The last lemma gives the prescribed odd root
once its degree is invertible modulo a known order bound.
-/

namespace Erdos203Work.Stripe720Centers

theorem recenter {G : Type*} [Monoid G] (g : G) (h q u v : ℕ)
    (period : g ^ (h * q) = 1) (inverse : q * u = 1 + h * v) :
    (g ^ (q * u)) ^ h = 1 ∧ (g ^ (q * u)) ^ q = g ^ q := by
  constructor
  · rw [← pow_mul, show q * u * h = (h * q) * u by ring, pow_mul,
      period, one_pow]
  · rw [← pow_mul, inverse, show (1 + h * v) * q = q + (h * q) * v by ring,
      pow_add, pow_mul, period, one_pow, mul_one]

theorem signed_inverse_period {G : Type*} [CommGroup G] (s g : G) (h : ℕ)
    (sign : s ^ 2 = 1) (period : g ^ h = 1) : (s * g⁻¹) ^ (2 * h) = 1 := by
  have hs : s ^ (2 * h) = 1 := by rw [pow_mul, sign, one_pow]
  have hg : (g⁻¹) ^ (2 * h) = 1 := by
    rw [Nat.mul_comm 2 h, pow_mul, inv_pow, period, inv_one, one_pow]
  rw [mul_pow, hs, hg, mul_one]

theorem root_from_inverse {G : Type*} [Monoid G] (g : G) (h E u v : ℕ)
    (period : g ^ h = 1) (inverse : E * u = 1 + h * v) :
    (g ^ u) ^ E = g := by
  rw [← pow_mul, Nat.mul_comm u E, inverse, pow_add, pow_mul, period,
    one_pow, pow_one, mul_one]

end Erdos203Work.Stripe720Centers
