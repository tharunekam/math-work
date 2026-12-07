import Lean

namespace MathFleet.MagicCubes.TwoGenerators

/-- The final numerical separation in the two-generator argument. -/
theorem power_separation (t : Nat) (ht : 3 ≤ t) : 4 * t ^ 8 < 2 ^ (t ^ 3) := by
  have hs : 9 ≤ t * t := Nat.mul_le_mul ht ht
  have hc : 9 * t ≤ t ^ 3 := by
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using Nat.mul_le_mul_right t hs
  have he : 2 + t * 8 < t ^ 3 := by omega
  have hp : t ^ 8 ≤ (2 ^ t) ^ 8 :=
    (Nat.pow_le_pow_iff_left (by decide : (8 : Nat) ≠ 0)).2
      (Nat.le_of_lt Nat.lt_two_pow_self)
  calc
    4 * t ^ 8 ≤ 4 * (2 ^ t) ^ 8 := Nat.mul_le_mul_left 4 hp
    _ = 2 ^ (2 + t * 8) := by rw [Nat.pow_add, Nat.pow_mul]
    _ < 2 ^ (t ^ 3) := Nat.pow_lt_pow_right (by decide) he

/-- The local divisibility estimates are incompatible with the real-size estimate. -/
theorem final_contradiction {u v p q : Nat} (hmin : 3 ≤ max u v)
    (hu : 2 ^ (u ^ 3) < p * q) (hv : 2 ^ (v ^ 3) < p * q)
    (hsize : p * q < 4 * (max u v) ^ 8) : False := by
  have h : 2 ^ ((max u v) ^ 3) < p * q := by
    rcases Nat.le_total u v with huv | hvu
    · simpa only [Nat.max_eq_right huv] using hv
    · simpa only [Nat.max_eq_left hvu] using hu
  exact Nat.lt_irrefl _ (Nat.lt_trans h (Nat.lt_trans hsize (power_separation _ hmin)))

#print axioms power_separation
#print axioms final_contradiction

end MathFleet.MagicCubes.TwoGenerators
