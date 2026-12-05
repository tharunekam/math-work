import Init

namespace MathFleet.W104.Mersenne

/-- The inverse exponent is the run missing its top bit, doubled. -/
theorem double_last_run {n k : Nat} (h : k + 1 = n) :
    2 * (2 ^ k - 1) = 2 ^ n - 2 := by
  subst n
  rw [Nat.mul_sub, Nat.mul_one, Nat.pow_succ, Nat.mul_comm 2]

/-- Negating a nonempty proper run modulo the group order gives its
complementary run, rotated through the initial run length. -/
theorem rotate_complement {n k : Nat} (h : k ≤ n) :
    2 ^ k * (2 ^ (n - k) - 1) = 2 ^ n - 2 ^ k := by
  rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_comm k (n - k), Nat.sub_add_cancel h]

#print axioms double_last_run
#print axioms rotate_complement
end MathFleet.W104.Mersenne
