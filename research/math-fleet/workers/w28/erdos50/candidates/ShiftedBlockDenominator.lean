import Mathlib

namespace MathFleet.W28.PrimeRatios

/-- Cancelling a divisor of p-1 from the Euler ratio of a two-step block leaves
a prime numerator and the indicated strictly smaller positive denominator. -/
theorem shifted_block_denominator (d k : ℕ) (hd : 0 < d) (hk : 0 < k)
    (hp : Nat.Prime (k * d + 1)) :
    let p := k * d + 1
    let t := 1 + k * (d - Nat.totient d)
    p * (d - Nat.totient d) + Nat.totient d = d * t ∧
      Nat.Coprime p t ∧ 0 < t ∧ t < p := by
  dsimp only
  have hφ : 0 < Nat.totient d := Nat.totient_pos.mpr hd
  have hle : Nat.totient d ≤ d := Nat.totient_le d
  have hsmall : d - Nat.totient d < d := by omega
  have hprod := Nat.mul_lt_mul_of_pos_left hsmall hk
  have ht : 1 + k * (d - Nat.totient d) < k * d + 1 := by omega
  have hpos : 0 < 1 + k * (d - Nat.totient d) := by omega
  refine ⟨?_, hp.coprime_iff_not_dvd.mpr ?_, hpos, ht⟩
  · calc
      (k * d + 1) * (d - Nat.totient d) + Nat.totient d =
          d * (k * (d - Nat.totient d)) + ((d - Nat.totient d) + Nat.totient d) := by ring
      _ = d * (1 + k * (d - Nat.totient d)) := by
        rw [Nat.sub_add_cancel hle]
        ring
  · intro hdiv
    exact (Nat.not_le_of_lt ht) (Nat.le_of_dvd hpos hdiv)

end MathFleet.W28.PrimeRatios
