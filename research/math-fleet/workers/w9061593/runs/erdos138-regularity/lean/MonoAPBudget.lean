import Init

namespace Erdos138.MonoAPBudget

/-- A base-two tower with a variable top exponent. -/
def tower (height exponent : Nat) : Nat :=
  match height with
  | 0 => exponent
  | n + 1 => 2 ^ tower n exponent

private theorem tower_strict {x y : Nat} (h : x < y) (height : Nat) :
    tower height x < tower height y := by
  induction height with
  | zero => exact h
  | succ _ ih => exact Nat.pow_lt_pow_right (by decide : 1 < 2) ih

/-- The registered H2 window is too long even if one grants a four-level
van der Waerden upper estimate for its required length. Primality only
makes the registered lower bound stronger. -/
theorem four_level_cutoff_exceeds_host {k M p : Nat}
    (hk : 3 ≤ k) (floor : 1024 * k * 2 ^ k ≤ p) (cap : p ≤ 4 * M) :
    tower 5 (k + 9) < tower 4 (M + 9) := by
  have scale := Nat.mul_le_mul_right (2 ^ k) hk
  have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  rw [Nat.mul_assoc] at floor
  have cutoff : 2 ^ (k + 9) < M + 9 := by
    rw [Nat.pow_add, show 2 ^ 9 = 512 by decide, Nat.mul_comm]
    omega
  exact tower_strict cutoff 4

/-- In particular the actual five-level Gowers corollary at the required
length has a strictly larger cutoff than the registered five-level host. -/
theorem gowers_cutoff_exceeds_host {k M p : Nat}
    (hk : 3 ≤ k) (floor : 1024 * k * 2 ^ k ≤ p) (cap : p ≤ 4 * M) :
    tower 5 (k + 9) < tower 5 (M + 9) := by
  have one : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
  have scale := Nat.mul_le_mul_left k one
  rw [Nat.mul_one] at scale
  rw [Nat.mul_assoc] at floor
  apply tower_strict
  omega

end Erdos138.MonoAPBudget
