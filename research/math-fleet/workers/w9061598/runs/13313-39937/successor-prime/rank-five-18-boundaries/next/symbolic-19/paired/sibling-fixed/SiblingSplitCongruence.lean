import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

namespace Erdos1052.SiblingSplit

/-- The two halves of the successors of fixed primes congruent to one
modulo 128 satisfy a joint congruence when the product is one modulo 2048. -/
theorem joint_dyadic_halves {a b u v : ℕ}
    (hu : 2 * u = 128 * a + 2) (hv : 2 * v = 128 * b + 2)
    (hN : (128 * a + 1) * (128 * b + 1) % 2048 = 1) :
    u % 64 = 1 ∧ v % 64 = 1 ∧ (u + v) % 1024 = 2 := by
  have hexpand : (128 * a + 1) * (128 * b + 1) =
      2048 * (8 * (a * b)) + 128 * (a + b) + 1 := by ring
  rw [hexpand] at hN
  omega

/-- For every assignment of the two distinct named tip subsets, dropping
factors congruent to one modulo 1024 preserves all three necessary tests. -/
theorem named_dyadic_halves {a b u v x y : ℕ}
    (hu : 2 * u = 128 * a + 2) (hv : 2 * v = 128 * b + 2)
    (hN : (128 * a + 1) * (128 * b + 1) % 2048 = 1)
    (hx : x % 1024 = u % 1024) (hy : y % 1024 = v % 1024) :
    x % 64 = 1 ∧ y % 64 = 1 ∧ (x + y) % 1024 = 2 := by
  obtain ⟨ha, hb, hsum⟩ := joint_dyadic_halves hu hv hN
  omega

/-- If neither a half-successor nor its predecessor prime is divisible by
three, the half-successor must be one modulo three. -/
theorem half_successor_mod_three {u : ℕ}
    (hunit : u % 3 ≠ 0) (hprime : (2 * u - 1) % 3 ≠ 0) :
    u % 3 = 1 := by omega

theorem split_mod_three {u v : ℕ} (hu : u % 3 ≠ 0) (hv : v % 3 ≠ 0)
    (hp : (2 * u - 1) % 3 ≠ 0) (ht : (2 * v - 1) % 3 ≠ 0) :
    (u * v) % 3 = 1 := by
  rw [Nat.mul_mod, half_successor_mod_three hu hp, half_successor_mod_three hv ht]

end Erdos1052.SiblingSplit
