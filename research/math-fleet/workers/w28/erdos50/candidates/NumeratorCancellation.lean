import Mathlib

namespace MathFleet.W28.PrimeRatios

/-- A factor of the unreduced numerator loses to cancellation only a divisor of the cancellation gcd. -/
theorem numerator_loss_divides_gcd :
    ∀ (a c G : ℕ), 0 < a → a ∣ c * G →
      a / Nat.gcd a c ∣ Nat.gcd a G := by
  intro a c G ha h
  have hpos : 0 < Nat.gcd a c := Nat.gcd_pos_of_pos_left c ha
  have hprod : a ∣ Nat.gcd a c * Nat.gcd a G :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr h
  apply (Nat.mul_dvd_mul_iff_left hpos).1
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)]
  exact hprod

end MathFleet.W28.PrimeRatios
