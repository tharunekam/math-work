import Init

/-!
# An exact denominator bound for the dyadic product estimate

The estimate is an arithmetic component of W154's supplier-subtree argument.
Formalization: sess-20261211-2242-f2f3.
-/

namespace DyadicRankF2f3

private theorem denominator_coefficient (X n : Nat) (fit : n + 1 ≤ X) :
    (X - (n + 1)) * (X + 1) < X * (X - n) := by
  have hs : X - n = X - (n + 1) + 1 := by omega
  have hg : X - (n + 1) < X := by omega
  rw [hs]
  simp only [Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_comm (X - (n + 1)) X]
  omega

private theorem denominator_step (X n : Nat) (fit : n + 1 ≤ X)
    (previous : (X - n) * (X + 1) ^ n ≤ X ^ (n + 1)) :
    (X - (n + 1)) * (X + 1) ^ (n + 1) < X ^ (n + 1 + 1) := by
  have hc := denominator_coefficient X n fit
  have hp : 0 < (X + 1) ^ n := Nat.pow_pos (by omega)
  calc
    (X - (n + 1)) * (X + 1) ^ (n + 1) =
        ((X - (n + 1)) * (X + 1)) * (X + 1) ^ n := by
      rw [Nat.pow_succ]
      ac_rfl
    _ < (X * (X - n)) * (X + 1) ^ n := Nat.mul_lt_mul_of_pos_right hc hp
    _ = X * ((X - n) * (X + 1) ^ n) := Nat.mul_assoc _ _ _
    _ ≤ X * X ^ (n + 1) := Nat.mul_le_mul_left X previous
    _ = X ^ (n + 1 + 1) := by rw [Nat.pow_succ X (n + 1), Nat.mul_comm]

/-- A polynomial upper bound obtained by clearing a positive denominator. -/
theorem denominator_aux (X n : Nat) (fit : n ≤ X) :
    (X - n) * (X + 1) ^ n ≤ X ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    exact Nat.le_of_lt (denominator_step X n fit (ih (by omega)))

/-- Positive powers make the cleared-denominator inequality strict. -/
theorem denominator_aux_strict (X n : Nat) (positive : 0 < n) (fit : n ≤ X) :
    (X - n) * (X + 1) ^ n < X ^ (n + 1) := by
  cases n with
  | zero => omega
  | succ n => exact denominator_step X n fit (denominator_aux X n (by omega))

/-- If the exponent is at most half the base, increasing the base by one
increases its power by less than a factor of two. -/
theorem denominator_bound (X n : Nat) (small : 2 * n ≤ X) :
    (X + 1) ^ n < 2 * X ^ n := by
  by_cases hz : n = 0
  · simp [hz]
  have hn : 0 < n := by omega
  have hs := denominator_aux_strict X n hn (by omega)
  have hc : X ≤ 2 * (X - n) := by omega
  have bound : X * (X + 1) ^ n < X * (2 * X ^ n) := by
    calc
      X * (X + 1) ^ n ≤ (2 * (X - n)) * (X + 1) ^ n :=
        Nat.mul_le_mul_right _ hc
      _ = 2 * ((X - n) * (X + 1) ^ n) := Nat.mul_assoc _ _ _
      _ < 2 * X ^ (n + 1) := Nat.mul_lt_mul_of_pos_left hs (by decide)
      _ = X * (2 * X ^ n) := by rw [Nat.pow_succ]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_left bound

/-- Every positive dyadic level has room for twice its own exponent. -/
theorem twice_level_le_power (L : Nat) (positive : 0 < L) : 2 * L ≤ 2 ^ L := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases hz : L = 0
    · simp [hz]
    have h := ih (by omega)
    calc
      2 * (L + 1) ≤ 2 * (2 * L) := by omega
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 h
      _ = 2 ^ (L + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- The denominator in the L-vertex product estimate costs less than one
additional binary digit. -/
theorem dyadic_denominator_bound (L : Nat) (hL : 2 ≤ L) :
    (2 ^ L + 1) ^ L < 2 ^ (L * L + 1) := by
  have h := denominator_bound (2 ^ L) L (twice_level_le_power L (by omega))
  rw [← Nat.pow_mul] at h
  simpa only [Nat.pow_succ, Nat.mul_comm] using h

end DyadicRankF2f3
