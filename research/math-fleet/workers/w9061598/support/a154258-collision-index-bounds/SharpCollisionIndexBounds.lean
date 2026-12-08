import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith

namespace A154258.CollisionIndexBounds

private theorem twice_previous_square_bound {b c : ℕ} (h : c ≤ 2 * b) :
    c ^ 2 + b ^ 2 + c ^ 2 ≤ (b + c) ^ 2 := by
  have product := Nat.mul_le_mul_right c h
  nlinarith only [product]

/-- A collision of a Fibonacci number plus a Fibonacci square at ordered indices
forces the large linear index to be one of 2t−2, 2t−1, 2t. -/
theorem sharp_collision_index_window {i s t j : ℕ}
    (ht : 3 ≤ t) (hj : 0 < j) (hjt : j < t) (hs : 0 < s) (hsi : s < i)
    (collision : Nat.fib i + (Nat.fib j) ^ 2 = Nat.fib s + (Nat.fib t) ^ 2) :
    2 * t ≤ i + 2 ∧ i ≤ 2 * t := by
  constructor
  · by_contra h
    let n := t - 3
    have ht' : t = n + 3 := by dsimp [n]; omega
    have hi' : i ≤ 2 * (n + 1) + 1 := by omega
    have hj' : j ≤ n + 2 := by omega
    have low := Nat.fib_mono hi'
    rw [Nat.fib_two_mul_add_one] at low
    change Nat.fib i ≤ Nat.fib (n + 2) ^ 2 + Nat.fib (n + 1) ^ 2 at low
    have small : Nat.fib j ^ 2 ≤ Nat.fib (n + 2) ^ 2 := by
      have hle := Nat.fib_mono hj'
      simpa only [pow_two] using Nat.mul_le_mul hle hle
    have adjacent : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
    have twice : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
      rw [Nat.fib_add_two]
      omega
    have gap := twice_previous_square_bound twice
    have recurrence : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
      Nat.fib_add_two (n := n + 1)
    rw [← recurrence, ← ht'] at gap
    have pos : 0 < Nat.fib s := Nat.fib_pos.mpr hs
    omega
  · by_contra h
    let n := t - 1
    let k := i - 2
    have ht' : t = n + 1 := by dsimp [n]; omega
    have hi' : i = k + 2 := by dsimp [k]; omega
    have hlarge : 2 * n + 1 ≤ k := by omega
    have hsmall : s ≤ k + 1 := by omega
    have large := Nat.fib_mono hlarge
    rw [Nat.fib_two_mul_add_one, ← ht'] at large
    have small := Nat.fib_mono hsmall
    have recurrence : Nat.fib i = Nat.fib k + Nat.fib (k + 1) := by
      rw [hi', Nat.fib_add_two]
    have pos : 0 < Nat.fib j ^ 2 := pow_pos (Nat.fib_pos.mpr hj) 2
    omega

end A154258.CollisionIndexBounds
