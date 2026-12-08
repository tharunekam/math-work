import Std

namespace Erdos1052.SplitForestDyadic

/-- An integer strictly above (1 - L/A)P is at least P whenever the
distance LP/A below P is less than one. All comparisons use natural numbers. -/
theorem integerLower {A L P T : Nat} (coefficient : L ≤ A) (distance : L * P < A)
    (near : (A - L) * P < A * T) : P ≤ T := by
  by_cases done : P ≤ T
  · exact done
  have next : T + 1 ≤ P := by omega
  have room := Nat.mul_le_mul_left A next
  rw [Nat.mul_add, Nat.mul_one] at room
  have split : (A - L) * P + L * P = A * P := by
    rw [← Nat.add_mul, Nat.sub_add_cancel coefficient]
  omega

/-- Below deficit k−2, the level-18 coefficient error of 1000/53^k cannot
place a power of two between the preceding integer and the odd power 53^d. -/
theorem sectorGap {k d b : Nat} (small : d + 3 ≤ k) (binary : 0 < b)
    (near : (53 ^ k - 1000) * 53 ^ d < 53 ^ k * 2 ^ b) : 53 ^ d < 2 ^ b := by
  have pos : 0 < 53 ^ d := Nat.pow_pos (by decide)
  have slack : 1000 * 53 ^ d < 53 ^ k := calc
    _ < 53 ^ 3 * 53 ^ d := Nat.mul_lt_mul_of_pos_right (by decide) pos
    _ = 53 ^ (d + 3) := by rw [Nat.pow_add, Nat.mul_comm]
    _ ≤ 53 ^ k := Nat.pow_le_pow_right (by decide) small
  have large : 1000 ≤ 1000 * 53 ^ d := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 1000 pos
  have floor := integerLower (Nat.le_trans large (Nat.le_of_lt slack)) slack near
  have odd : 53 ^ d % 2 = 1 := calc
    _ = (53 % 2) ^ d % 2 := Nat.pow_mod _ _ _
    _ = 1 := by simp
  have even : 2 ^ b % 2 = 0 := by
    cases b with
    | zero => omega
    | succ b => simp [Nat.pow_succ]
  omega

/-- A rational lower bound for the normalized cyclotomic coefficient and
a strict Euler improvement imply the positive dyadic gap for any sector.
No composition or least-prime hypothesis on the cofactor is necessary. -/
theorem sectorGapOfEuler {k d b numerator denominator : Nat}
    (small : d + 3 ≤ k) (binary : 0 < b)
    (coefficient : (53 ^ k - 1000) * denominator ≤ 53 ^ k * numerator)
    (euler : numerator * 53 ^ d < denominator * 2 ^ b) : 53 ^ d < 2 ^ b := by
  apply sectorGap small binary
  apply Nat.lt_of_mul_lt_mul_right (a := denominator)
  calc
    (53 ^ k - 1000) * 53 ^ d * denominator =
      ((53 ^ k - 1000) * denominator) * 53 ^ d := Nat.mul_right_comm _ _ _
    _ ≤ (53 ^ k * numerator) * 53 ^ d := Nat.mul_le_mul_right _ coefficient
    _ < 53 ^ k * (denominator * 2 ^ b) := by
      simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left euler (Nat.pow_pos (by decide : 0 < 53) (n := k))
    _ = 53 ^ k * 2 ^ b * denominator := by rw [Nat.mul_comm denominator (2 ^ b), Nat.mul_assoc]

end Erdos1052.SplitForestDyadic
