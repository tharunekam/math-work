import FormalConjecturesUtil

/-! # Equal-length digit continuations in a Sidon set -/

namespace Erdos1191Research

/-- If two distinct prefixes both accept the suffix values `x` and `y`, the
corresponding four concatenations cannot all belong to a Sidon set unless
the two suffix values coincide. Here `b^t` shifts a prefix by `t` digits. -/
theorem sidon_prefix_suffix_collision {A : Set ℕ} (hA : IsSidon A)
    {b t u v x y : ℕ} (hb : 0 < b) (huv : u ≠ v)
    (hux : u * b^t + x ∈ A) (huy : u * b^t + y ∈ A)
    (hvx : v * b^t + x ∈ A) (hvy : v * b^t + y ∈ A) : x = y := by
  have hpow : 0 < b^t := pow_pos hb _
  have hne : u * b^t ≠ v * b^t := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact (Nat.mul_lt_mul_of_pos_right h hpow).ne
    · exact (Nat.mul_lt_mul_of_pos_right h hpow).ne'
  have hsum : (u * b^t + x) + (v * b^t + y) =
      (u * b^t + y) + (v * b^t + x) := by omega
  rcases hA _ hux _ huy _ hvy _ hvx hsum with h | h
  · exact Nat.add_left_cancel h.1
  · exact (hne (Nat.add_right_cancel h.1)).elim

end Erdos1191Research
