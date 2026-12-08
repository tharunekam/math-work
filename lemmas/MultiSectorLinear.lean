import Init

set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

namespace MultiSectorLinear

def num : Nat := 65 * (53 ^ 10 + 1)
def den : Nat := 64 * 53 ^ 10

/-- The integer weight of every sector with a strict positive dyadic gap is positive. -/
theorem weight_pos {d b : Nat} (h : 53 ^ d < 2 ^ b) : 4021 * d < 702 * b := by
  apply (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp
  calc
    2 ^ (4021 * d) = (2 ^ 4021) ^ d := Nat.pow_mul .. 
    _ ≤ (53 ^ 702) ^ d := Nat.pow_le_pow_left (by decide) d
    _ = (53 ^ d) ^ 702 := by rw [← Nat.pow_mul, Nat.mul_comm 702 d, Nat.pow_mul]
    _ < (2 ^ b) ^ 702 := Nat.pow_lt_pow_left h (by decide)
    _ = 2 ^ (702 * b) := by rw [← Nat.pow_mul, Nat.mul_comm b 702]

/-- A bound at the largest exponent bounds every earlier ratio of the same powers. -/
private theorem restrict_ratio {a b u v n m : Nat} (huv : u ≤ v) (hn : n ≤ m)
    (h : a * v ^ m < b * u ^ m) : a * v ^ n < b * u ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  apply Nat.lt_of_mul_lt_mul_right (a := u ^ k)
  calc
    a * v ^ n * u ^ k ≤ a * v ^ n * v ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huv k)
    _ < b * u ^ n * u ^ k := by simpa only [Nat.pow_add, Nat.mul_assoc] using h

/-- Clear the sector denominators using integer power inequalities only. -/
private theorem weight_bound {d b c : Nat} (hcap : den * 2 ^ b < num * 53 ^ d)
    (hscaled : num ^ 702 * 9001 ^ d < (den ^ 702 * 2 ^ c) * 9000 ^ d) :
    702 * b < 4021 * d + c := by
  have upperGap : den ^ 702 * 2 ^ (702 * b) < num ^ 702 * (53 ^ 702) ^ d := by
    have raised := Nat.pow_lt_pow_left hcap (by decide : 702 ≠ 0)
    simpa only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b 702, Nat.mul_comm d 702] using raised
  have upperSlope : 9000 ^ d * (53 ^ 702) ^ d ≤ 9001 ^ d * 2 ^ (4021 * d) := by
    have raised := Nat.pow_le_pow_left (by decide : 9000 * 53 ^ 702 ≤ 9001 * 2 ^ 4021) d
    simpa only [Nat.mul_pow, Nat.pow_mul] using raised
  apply (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp
  apply Nat.lt_of_mul_lt_mul_left (a := den ^ 702 * 9000 ^ d)
  calc
    den ^ 702 * 9000 ^ d * 2 ^ (702 * b) = 9000 ^ d * (den ^ 702 * 2 ^ (702 * b)) := by ac_rfl
    _ < 9000 ^ d * (num ^ 702 * (53 ^ 702) ^ d) :=
      Nat.mul_lt_mul_of_pos_left upperGap (Nat.pow_pos (by decide))
    _ = num ^ 702 * (9000 ^ d * (53 ^ 702) ^ d) := by ac_rfl
    _ ≤ num ^ 702 * (9001 ^ d * 2 ^ (4021 * d)) := Nat.mul_le_mul_left _ upperSlope
    _ = (num ^ 702 * 9001 ^ d) * 2 ^ (4021 * d) := by ac_rfl
    _ < (den ^ 702 * 2 ^ c * 9000 ^ d) * 2 ^ (4021 * d) :=
      Nat.mul_lt_mul_of_pos_right hscaled (Nat.pow_pos (by decide))
    _ = den ^ 702 * 9000 ^ d * 2 ^ (4021 * d + c) := by rw [Nat.pow_add]; ac_rfl

theorem weight_budget16 {d b : Nat} (hd : d ≤ 6703) (hcap : den * 2 ^ b < num * 53 ^ d) :
    702 * b ≤ 4021 * d + 16 := by
  have cert : num ^ 702 * 9001 ^ 6703 < den ^ 702 * 2 ^ 17 * 9000 ^ 6703 := by decide
  have budget := weight_bound hcap (restrict_ratio (by decide : 9000 ≤ 9001) hd cert)
  omega

theorem weight_budget15 {d b : Nat} (hd : d ≤ 1790) (hcap : den * 2 ^ b < num * 53 ^ d) :
    702 * b ≤ 4021 * d + 15 := by
  have cert : num ^ 702 * 9001 ^ 1790 < den ^ 702 * 2 ^ 16 * 9000 ^ 1790 := by decide
  have budget := weight_bound hcap (restrict_ratio (by decide : 9000 ≤ 9001) hd cert)
  omega

end MultiSectorLinear
