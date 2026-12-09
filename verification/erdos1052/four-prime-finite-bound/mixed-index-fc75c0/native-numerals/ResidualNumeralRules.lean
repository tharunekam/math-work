import Init

namespace ResidualNumerals

/-- The fuel is the number of base-sixteen digits available for the exponent. -/
def powMod (m b : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | f + 1, e => (powMod m b f (e / 16)) ^ 16 * b ^ (e % 16) % m

/-- The modular calculation computes the ordinary power modulo the same modulus. -/
theorem powMod_correct (m b : Nat) : ∀ (f e : Nat), e < 16 ^ f →
    powMod m b f e = b ^ e % m
  | 0, e, h => by
    have he : e = 0 := by rw [Nat.pow_zero] at h; omega
    subst e
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [Nat.pow_succ] at h; omega
    rw [powMod, powMod_correct m b f (e / 16) hlt]
    have he : e = (e / 16)*16 + e%16 := by omega
    calc
      _ = ((b^(e/16))^16) * b^(e%16) % m := by
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      _ = b^e % m := by
        rw [← Nat.pow_mul, ← Nat.pow_add, ← he]

/-- A final residue of one less than the modulus gives the claimed exact divisor. -/
theorem root_divides (b e q f : Nat) (hw : e < 16 ^ f) (hq : 1 < q)
    (h : powMod q b f e = q - 1) : q ∣ b ^ e + 1 := by
  rw [powMod_correct q b f e hw] at h
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h, Nat.mod_eq_of_lt hq,
    Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mod_self]

#print axioms powMod_correct
#print axioms root_divides
end ResidualNumerals
