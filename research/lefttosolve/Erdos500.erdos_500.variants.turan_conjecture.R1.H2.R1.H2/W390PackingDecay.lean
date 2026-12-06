import W390BinaryDecay
import Mathlib.Tactic.NormNum

namespace W390PackingDecay

/-- Beyond four, the square of an integer is bounded by its binary exponential. -/
theorem square_le_two_pow {L : ℕ} (hL : 4 ≤ L) :
    L ^ 2 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    calc
      (L + 1) ^ 2 ≤ 2 * L ^ 2 := by
        nlinarith only [hL, Nat.mul_le_mul_left L hL]
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (L + 1) := by rw [pow_succ, Nat.mul_comm]

/-- A polynomial bound for the column count with an explicit binary exponent. -/
theorem sixth_power_le {B L : ℕ} (hL : 4 ≤ L)
    (hB : B ≤ 2 ^ (L - 4)) :
    (16 * B * L) ^ 6 ≤ 2 ^ (9 * L) := by
  have hB6 : B ^ 6 ≤ (2 ^ (L - 4)) ^ 6 :=
    pow_le_pow_left₀ (Nat.zero_le _) hB 6
  have hL6 : L ^ 6 ≤ (2 ^ L) ^ 3 := by
    calc
      L ^ 6 = (L ^ 2) ^ 3 := by rw [← pow_mul]
      _ ≤ (2 ^ L) ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (square_le_two_pow hL) 3
  calc
    (16 * B * L) ^ 6 = 2 ^ 24 * (B ^ 6 * L ^ 6) := by
      norm_num [mul_pow, Nat.mul_assoc]
    _ ≤ 2 ^ 24 * ((2 ^ (L - 4)) ^ 6 * (2 ^ L) ^ 3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hB6 hL6)
    _ = 2 ^ (9 * L) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      nlinarith only [Nat.sub_add_cancel hL]

end W390PackingDecay
