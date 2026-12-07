import Mathlib

namespace MathFleet.MagicCubes.TwoGenerators

/-- The final numerical separation is uniform in all exponents. -/
theorem power_separation (t : ℕ) (ht : 3 ≤ t) : 4 * t ^ 8 < 2 ^ (t ^ 3) := by
  have hs : 9 ≤ t ^ 2 := by
    calc
      9 = 3 * 3 := by decide
      _ ≤ t * t := Nat.mul_le_mul ht ht
      _ = t ^ 2 := by ring
  have hlarge := Nat.mul_le_mul_right t hs
  have he : 2 + t * 8 < t ^ 3 := by nlinarith
  have hp : t ^ 8 ≤ (2 ^ t) ^ 8 :=
    (Nat.pow_le_pow_iff_left (by decide : (8 : ℕ) ≠ 0)).2
      (Nat.le_of_lt Nat.lt_two_pow_self)
  calc
    4 * t ^ 8 ≤ 4 * (2 ^ t) ^ 8 := Nat.mul_le_mul_left 4 hp
    _ = 2 ^ (2 + t * 8) := by
      rw [pow_add, pow_mul]
      <;> norm_num
    _ < 2 ^ (t ^ 3) := Nat.pow_lt_pow_right (by decide) he

/-- Contradiction after the local valuations and archimedean estimates have been supplied. -/
theorem final_contradiction {u v p q : ℕ} (hmin : 3 ≤ max u v)
    (hu : 2 ^ (u ^ 3) < p * q) (hv : 2 ^ (v ^ 3) < p * q)
    (hsize : p * q < 4 * (max u v) ^ 8) : False := by
  have h : 2 ^ ((max u v) ^ 3) < p * q := by
    rcases le_total u v with huv | hvu
    · simpa [max_eq_right huv] using hv
    · simpa [max_eq_left hvu] using hu
  exact (lt_asymm h (hsize.trans (power_separation _ hmin)))

#print axioms power_separation
#print axioms final_contradiction

end MathFleet.MagicCubes.TwoGenerators
