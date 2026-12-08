import Mathlib.Tactic

namespace E138Regularity.GowersIndicatorTransfer

/-- The logarithm of the actual 4096(k+1)^3 2^k threshold incurs
only a linear loss before raising to the order-s cube power. -/
theorem dyadic_cube_threshold_growth {k : ℕ} (hk : 6 ≤ k) :
    4 * k + 15 ≤ 2 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc
      4 * (n + 1) + 15 ≤ 2 * (4 * n + 15) := by omega
      _ ≤ 2 * 2 ^ (n + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ ((n + 1) + 1) := by rw [pow_succ, Nat.mul_comm]

/-- Integer comparison behind the sixteenth-root reserve in the actual
registered height. It includes the loss from rounding to a true set,
the order-s power in the cube statistic, and Gowers's published
degree-(s−1) partition exponent. -/
theorem registered_gowers_partition_exponent {k s : ℕ} (hk : 6 ≤ k) (hs : s + 1 ≤ k) :
    16 * ((4 * k + 15) * 2 ^ s) * 2 ^ (2 ^ (s + 9)) ≤ 2 ^ (3 * 2 ^ (k + 7)) := by
  have scalar := dyadic_cube_threshold_growth hk
  have linear : 4 + (k + 1) + s ≤ 2 ^ (k + 7) := calc
    _ ≤ 4 * k + 15 := by omega
    _ ≤ 2 ^ (k + 1) := scalar
    _ ≤ 2 ^ (k + 7) := Nat.pow_le_pow_right (by decide) (by omega)
  have degree : 2 ^ (s + 9) ≤ 2 * 2 ^ (k + 7) := calc
    _ ≤ 2 ^ ((k + 7) + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_succ, Nat.mul_comm]
  calc
    _ ≤ 16 * (2 ^ (k + 1) * 2 ^ s) * 2 ^ (2 ^ (s + 9)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ scalar))
    _ = 2 ^ (4 + (k + 1) + s + 2 ^ (s + 9)) := by
      simp only [pow_add]
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end E138Regularity.GowersIndicatorTransfer
