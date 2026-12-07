prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erdos77TracePower

/-- Homogeneous lifting of a checked one-block integer certificate.
The hypotheses retain the denominator exactly. -/
theorem lift (a b c x y B u : Nat)
    (base : a^(x+y) ≤ c*b^x)
    (tilt : B*b^(x*u) ≤ a^((x+y)*u)) (pos : 0 < b) : B ≤ c^u := by
  have bound := Nat.pow_le_pow_left base u
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at bound
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans tilt bound) (Nat.pow_pos pos)

/-- An unfilled block can be padded without lowering its tilted upper bound. -/
theorem pad (a b B X Y x y : Nat) (le : b ≤ a) (one : 0 < a)
    (xx : x ≤ X) (yy : y ≤ Y) (tilt : B * b^x ≤ a^(x+y)) :
    B * b^X ≤ a^(X+Y) := by
  have extra : b^(X-x) ≤ a^(X-x) := Nat.pow_le_pow_left le _
  have pair := Nat.mul_le_mul tilt extra
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add] at pair
  rw [show x+(X-x)=X by omega, show x+y+(X-x)=X+y by omega] at pair
  exact Nat.le_trans pair (Nat.pow_le_pow_right one (by omega))

/-- With t=floor(k/32), both binomial factors in the maximum-clique
trace cover cost at most 2^(7(t+1)) each. Their product fits below the
classical first-moment scale for every k≥256. -/
theorem trace_cost (k A B : Nat) (hk : 256 ≤ k)
    (left : A * 31^(k-k/32) ≤ 32^k)
    (right : B * 31^k ≤ 32^(k+k/32)) :
    A*B ≤ 2^((k-2)/2) := by
  let t := k/32
  let u := t+1
  have tu : t ≤ u := by omega
  have kx : k-t ≤ 31*u := by dsimp [t,u]; omega
  have ky : k ≤ 32*u := by dsimp [t,u]; omega
  have boundA := pad 32 31 A (31*u) u (k-t) t (by decide) (by decide) kx tu
    (by rw [show k-t+t=k by dsimp [t]; omega]; exact left)
  have boundB := pad 32 31 B (32*u) u k t (by decide) (by decide) ky tu right
  rw [show 31*u+u=(31+1)*u by omega] at boundA
  rw [show 32*u+u=(32+1)*u by omega] at boundB
  have a := lift 32 31 128 31 1 A u (by decide) boundA (by decide)
  have b := lift 32 31 128 32 1 B u (by decide) boundB (by decide)
  have both := Nat.mul_le_mul a b
  rw [show 128=2^7 by decide, ← Nat.pow_mul, ← Nat.pow_add] at both
  exact Nat.le_trans both (Nat.pow_le_pow_right (by decide) (by dsimp [u,t]; omega))

end Erdos77TracePower

#print axioms Erdos77TracePower.lift
#print axioms Erdos77TracePower.pad
#print axioms Erdos77TracePower.trace_cost
