import ExactDoublingObstruction
import Mathlib.Algebra.IsPrimePow

/-! Integer losses along a fixed prime-power progression for the Sidon maximum.
The binary setting is treated in upstream discussion #140964. The argument below
handles any prime-power base and gives a loss of at least the base minus one. -/

namespace W91.PrimePowerRayDrops

open W91.ExactDoublingObstruction

private theorem fourth_power_upper (m : ℕ) : squareSize (m * m) ≤ m * (m + 1) + 1 := by
  have h := W91.CanonicalLindstrom.square_upper (m ^ 2)
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)] at h
  have hn : squareSize (m ^ 2) ≤ m ^ 2 + m + 1 := by exact_mod_cast h
  simpa only [pow_two, Nat.mul_add, Nat.mul_one] using hn

private theorem iterate_loss (b m D : ℕ) (f : ℕ → ℕ) (hb : 2 ≤ b)
    (hzero : m+2 ≤ f 0) (hstep : ∀ j < D, b*f j ≤ f (j+1) + (b-2)) :
    ∀ j < D, b^(j+1)*(m+1)+2 ≤ f (j+1) := by
  intro j
  induction j with
  | zero =>
    intro hj
    have low := Nat.mul_le_mul_left b hzero
    have step := hstep 0 hj
    simp only [Nat.zero_add] at step
    rw [Nat.mul_add] at low
    simp only [Nat.zero_add, pow_one, Nat.mul_add, Nat.mul_one]
    omega
  | succ j ih =>
    intro hj
    have low := Nat.mul_le_mul_left b (ih (by omega))
    have step := hstep (j+1) hj
    have multiply : b*(b^(j+1)*(m+1)) = b^(j+1+1)*(m+1) := by
      rw [pow_succ b (j+1)]
      ring
    rw [Nat.mul_add, multiply] at low
    omega

/-- A one-mark surplus at a power forces a loss of at least b−1 marks at an adjacent
pair of powers. The last possible starting exponent is 2a+1. -/
theorem drop_from_surplus (b a : ℕ) (hb : 2 ≤ b)
    (hs : b ^ a + 1 ≤ squareSize (b ^ a)) :
    ∃ n, a ≤ n ∧ n ≤ 2*a+1 ∧
      squareSize (b ^ (n+1)) + (b-2) < b * squareSize (b ^ n) := by
  by_contra! hall
  let m := b ^ (a+1)
  let f (j : ℕ) := squareSize (b ^ (a+1+j))
  have next : b * b ^ a = m := by
    dsimp [m]
    rw [pow_succ, Nat.mul_comm]
  have first := hall a (by omega) (by omega)
  have low := Nat.mul_le_mul_left b hs
  rw [Nat.mul_add, Nat.mul_one, next] at low
  change b*squareSize (b^a) ≤ squareSize m + (b-2) at first
  have seed : m+2 ≤ f 0 := by
    change m+2 ≤ squareSize m
    omega
  have steps (j : ℕ) (hj : j < a+1) : b*f j ≤ f (j+1) + (b-2) := by
    simpa only [f, Nat.add_assoc] using hall (a+1+j) (by omega) (by omega)
  have last := iterate_loss b m (a+1) f hb seed steps a (by omega)
  change m*(m+1)+2 ≤ squareSize (b^(a+1+(a+1))) at last
  have power : b^(a+1+(a+1)) = m*m := pow_add b (a+1) (a+1)
  rw [power] at last
  have upper := fourth_power_upper m
  omega

/-- The same fixed prime-power ray has a drop in every exponent block [a, 2a+1]. -/
theorem prime_power_ray_drop {b : ℕ} (hb : IsPrimePow b) (a : ℕ) (ha : 0 < a) :
    ∃ n, a ≤ n ∧ n ≤ 2*a+1 ∧
      squareSize (b ^ (n+1)) + (b-2) < b * squareSize (b ^ n) := by
  apply drop_from_surplus b a hb.two_le
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff b).mp hb
  rw [← pow_mul]
  exact W38.BoseChowlaField.primePower_square_lower p (e*a) hp (ne_of_gt (Nat.mul_pos he ha))

theorem arbitrarily_late_on_one_ray {b : ℕ} (hb : IsPrimePow b) (K : ℕ) :
    ∃ n, K < n ∧ squareSize (b ^ (n+1)) + (b-2) < b * squareSize (b ^ n) := by
  obtain ⟨n,hn,_,hd⟩ := prime_power_ray_drop hb (K+1) (by omega)
  exact ⟨n,by omega,hd⟩

end W91.PrimePowerRayDrops
