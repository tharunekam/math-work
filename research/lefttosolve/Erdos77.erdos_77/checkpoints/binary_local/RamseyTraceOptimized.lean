prelude
import RamseyTracePower

namespace Erdos77TracePower

/-- Exact admissible large-k entropy cost for trace width floor(k/25).
A quarter-bit of block slack absorbs the ceiling without real logarithms. -/
theorem trace_cost_twenty_five (k A B : Nat) (hk : 1400 ≤ k)
    (left : A * 24^(k-k/25) ≤ 25^k)
    (right : B * 25^k ≤ 26^(k+k/25)) :
    A*B ≤ 2^((k-2)/2) := by
  let t := k/25
  let u := t+1
  have tu : t ≤ u := by omega
  have kx : k-t ≤ 24*u := by dsimp [t,u]; omega
  have ky : k ≤ 25*u := by dsimp [t,u]; omega
  have boundA := pad 25 24 A (24*u) u (k-t) t (by decide) (by decide) kx tu
    (by rw [show k-t+t=k by dsimp [t]; omega]; exact left)
  have boundB := pad 26 25 B (25*u) u k t (by decide) (by decide) ky tu right
  rw [show 24*u+u=(24+1)*u by omega] at boundA
  rw [show 25*u+u=(25+1)*u by omega] at boundB
  have a := lift 25 24 67 24 1 A u (by decide) boundA (by decide)
  have b := lift 26 25 70 25 1 B u (by decide) boundB (by decide)
  have both := Nat.mul_le_mul a b
  rw [← Nat.mul_pow] at both
  have block : (67*70)^4 ≤ 2^49 := by decide
  have raised := Nat.pow_le_pow_left block u
  rw [← Nat.pow_mul (67*70) 4 u, Nat.mul_comm 4 u, Nat.pow_mul (67*70) u 4,
    ← Nat.pow_mul 2 49 u] at raised
  have cost := Nat.le_trans (Nat.pow_le_pow_left both 4) raised
  have slack : 49*u ≤ (k-2)/2*4 := by dsimp [u,t]; omega
  have bound := Nat.le_trans cost (Nat.pow_le_pow_right (by decide : 0<2) slack)
  rw [Nat.pow_mul] at bound
  apply Nat.le_of_not_lt
  intro bad
  exact (Nat.not_lt_of_ge bound) (Nat.pow_lt_pow_left bad (by decide : 4 ≠ 0))

end Erdos77TracePower

#print axioms Erdos77TracePower.trace_cost_twenty_five
