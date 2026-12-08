import Mathlib

/-! # Removing the common exponent in a multiplicative sieve bound -/

namespace Fleet687.Bonferroni

/-- Lift the scale and modulus inequalities to a common exponent and cancel
it by monotonicity. All rewriting takes place with symbolic exponents. -/
theorem sieve_modulus_scale {x B C D s t m v k e : ℕ}
    (hx : 0 < x) (hn : m * s ≠ 0)
    (scale : B ^ s ≤ (2 * x) ^ t)
    (modulus : D ^ m ≤ (2 * C * x) ^ m * B ^ v)
    (budget : (m * s + t * v) * k ≤ e * (m * s))
    (constant : e ≤ 4 * k) :
    D ^ k ≤ (16 * C) ^ k * x ^ e := by
  let y := 2 * x
  have hy : 0 < y := Nat.mul_pos (by decide) hx
  have pc : 2 * C * x = C * y := by dsimp [y]; ring
  have scaled : D ^ (m * s) ≤ C ^ (m * s) * y ^ (m * s + t * v) := by
    calc
      D ^ (m * s) = (D ^ m) ^ s := pow_mul ..
      _ ≤ ((2 * C * x) ^ m * B ^ v) ^ s := Nat.pow_le_pow_left modulus s
      _ = ((C * y) ^ m) ^ s * (B ^ v) ^ s := by rw [pc, mul_pow]
      _ = (C * y) ^ (m * s) * (B ^ s) ^ v := by
        simp only [← pow_mul, Nat.mul_comm v s]
      _ ≤ (C * y) ^ (m * s) * (y ^ t) ^ v :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale v)
      _ = C ^ (m * s) * y ^ (m * s + t * v) := by
        simp only [mul_pow, pow_add, ← pow_mul, mul_assoc]
  have scaled_k : (D ^ k) ^ (m * s) ≤ (C ^ k * y ^ e) ^ (m * s) := by
    calc
      (D ^ k) ^ (m * s) = (D ^ (m * s)) ^ k := by
        simp only [← pow_mul, Nat.mul_comm k (m * s)]
      _ ≤ (C ^ (m * s) * y ^ (m * s + t * v)) ^ k := Nat.pow_le_pow_left scaled k
      _ = (C ^ k) ^ (m * s) * y ^ ((m * s + t * v) * k) := by
        simp only [mul_pow, ← pow_mul, Nat.mul_comm k (m * s)]
      _ ≤ (C ^ k) ^ (m * s) * (y ^ e) ^ (m * s) := by
        apply Nat.mul_le_mul_left
        simpa only [← pow_mul] using Nat.pow_le_pow_right hy budget
      _ = (C ^ k * y ^ e) ^ (m * s) := (mul_pow ..).symm
  have root := (Nat.pow_le_pow_iff_left hn).mp scaled_k
  have two : (2 : ℕ) ^ e ≤ 16 ^ k := calc
    (2 : ℕ) ^ e ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by decide) constant
    _ = 16 ^ k := pow_mul ..
  calc
    D ^ k ≤ C ^ k * (2 * x) ^ e := root
    _ = C ^ k * (2 ^ e * x ^ e) := congrArg (fun z => C ^ k * z) (mul_pow ..)
    _ = (C ^ k * 2 ^ e) * x ^ e := (mul_assoc ..).symm
    _ = (2 ^ e * C ^ k) * x ^ e := congrArg (fun z => z * x ^ e) (mul_comm ..)
    _ ≤ (16 ^ k * C ^ k) * x ^ e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ two)
    _ = (16 * C) ^ k * x ^ e := congrArg (fun z => z * x ^ e) (mul_pow ..).symm

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.sieve_modulus_scale
