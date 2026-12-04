import Mathlib.Data.Nat.BinaryRec

/-!
# Fast modular arithmetic for kernel-checkable Fermat witnesses

This executable module has no finite-field imports. Exponent recursion uses
Mathlib's `Nat.binaryRec`, which halves the exponent and uses its bit length
as its termination measure. Every multiplication is reduced modulo the input.
A false witness makes no primality assertion; soundness is in FermatComposite.
-/

set_option autoImplicit false

namespace Row6.FermatComposite

/-- Modular exponentiation by repeated squaring and exponent halving. -/
def fastModPow (a b m : Nat) : Nat :=
  Nat.binaryRec (1 % m) (fun bit _ r =>
    if bit then ((r * r) % m * (a % m)) % m else (r * r) % m) b

theorem fastModPow_bit_false (a b m : Nat) :
    fastModPow a (Nat.bit false b) m =
      (fastModPow a b m * fastModPow a b m) % m := by
  rw [fastModPow, Nat.binaryRec_eq]
  · rfl
  · left
    simp

theorem fastModPow_bit_true (a b m : Nat) :
    fastModPow a (Nat.bit true b) m =
      ((fastModPow a b m * fastModPow a b m) % m * (a % m)) % m := by
  rw [fastModPow, Nat.binaryRec_eq]
  · rfl
  · exact Or.inr (fun _ => rfl)

/-- The implementation agrees with ordinary modular exponentiation for every
natural base, exponent, and modulus, including modulus zero. -/
theorem fastModPow_eq (a b m : Nat) : fastModPow a b m = a ^ b % m := by
  refine Nat.binaryRec ?_ ?_ b
  · simp [fastModPow]
  · rintro (_ | _) n ih
    · rw [fastModPow_bit_false, ih, Nat.bit_false_apply,
        Nat.mul_comm 2 n, Nat.pow_mul, Nat.pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · rw [fastModPow_bit_true, ih, Nat.bit_true_apply,
        Nat.pow_succ, Nat.mul_comm 2 n, Nat.pow_mul, Nat.pow_two]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- A guarded Fermat witness. False does not certify primality. -/
def fermatWitness (a p : Nat) : Bool :=
  decide (1 < a) && decide (a < p) && (fastModPow a (p - 1) p != 1)

/-- A fixed three-base compositeness filter. It is deliberately incomplete. -/
def composite235 (p : Nat) : Bool :=
  fermatWitness 2 p || fermatWitness 3 p || fermatWitness 5 p

theorem witness_fifteen : fermatWitness 2 15 = true := by decide +kernel

/-- Base two misses this Mersenne composite. -/
theorem base_two_misses_2047 : fermatWitness 2 2047 = false := by decide +kernel

theorem base_three_detects_2047 : fermatWitness 3 2047 = true := by decide +kernel

/-- A concrete limitation: all three selected bases miss this Carmichael number. -/
theorem three_bases_miss_1729 : composite235 1729 = false := by decide +kernel

/-- A 64-bit candidate verifies that exponentiation does not iterate over its
numeric exponent. This is a compositeness witness, not a primality test. -/
theorem witness_64_bit : fermatWitness 2 18446744073709551615 = true := by
  decide +kernel

end Row6.FermatComposite

#print axioms Row6.FermatComposite.fastModPow_bit_false
#print axioms Row6.FermatComposite.fastModPow_bit_true
#print axioms Row6.FermatComposite.fastModPow_eq
#print axioms Row6.FermatComposite.witness_fifteen
#print axioms Row6.FermatComposite.base_two_misses_2047
#print axioms Row6.FermatComposite.base_three_detects_2047
#print axioms Row6.FermatComposite.three_bases_miss_1729
#print axioms Row6.FermatComposite.witness_64_bit
