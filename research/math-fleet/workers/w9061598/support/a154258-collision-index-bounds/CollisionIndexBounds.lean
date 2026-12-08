import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith

namespace A154258.CollisionIndexBounds

private theorem square_mono {a b : ℕ} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  simpa only [pow_two] using Nat.mul_le_mul h h

private theorem square_gap {b c : ℕ} (hb : 0 < b) (hbc : b ≤ c) :
    b ^ 2 + b ^ 2 + c ^ 2 < (b + c) ^ 2 := by
  have hmul := Nat.mul_le_mul_left b hbc
  have hpos := Nat.mul_pos hb hb
  nlinarith only [hmul, hpos]

/-- For a collision F_i + F_j² = F_s + F_t² with both index pairs
strictly ordered, the upper linear index is within a fixed window of 2t. -/
theorem collision_index_window {i s t j : ℕ}
    (ht : 32 ≤ t) (_hj : 2 ≤ j) (hjt : j < t) (hs : 2 ≤ s) (hsi : s < i)
    (collision : Nat.fib i + (Nat.fib j) ^ 2 = Nat.fib s + (Nat.fib t) ^ 2) :
    2 * t ≤ i + 5 ∧ i ≤ 2 * t + 2 := by
  constructor
  · by_contra h
    let n := t - 3
    have ht' : t = n + 3 := by dsimp [n]; omega
    have hi' : i ≤ 2 * n + 1 := by omega
    have hj' : j ≤ n + 2 := by omega
    have low := Nat.fib_mono hi'
    rw [Nat.fib_two_mul_add_one] at low
    have small := square_mono (Nat.fib_mono hj')
    have adjacent : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
    have earlier := square_mono adjacent
    have pos : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
    have next : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_le_fib_succ
    have gap := square_gap pos next
    have recurrence : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
      Nat.fib_add_two (n := n + 1)
    rw [← recurrence, ← ht'] at gap
    omega
  · by_contra h
    let k := i - 2
    have hi' : i = k + 2 := by dsimp [k]; omega
    have hbig : 2 * t + 1 ≤ k := by omega
    have hsmall : s ≤ k + 1 := by omega
    have big := Nat.fib_mono hbig
    rw [Nat.fib_two_mul_add_one] at big
    have small := Nat.fib_mono hsmall
    have recurrence : Nat.fib i = Nat.fib k + Nat.fib (k + 1) := by
      rw [hi', Nat.fib_add_two]
    have pos : 0 < Nat.fib (t + 1) := Nat.fib_pos.mpr (Nat.succ_pos t)
    have posSq : 0 < (Nat.fib (t + 1)) ^ 2 := pow_pos pos 2
    omega

end A154258.CollisionIndexBounds
