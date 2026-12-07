import LayerGcd

/-! # Fermat gcd witnesses for the forced odd cofactors

The digit recurrence follows the modular exponentiation used in
@astandrik's accepted Erdős 1052 ternary support checker.
-/

namespace E1052Simultaneous

def residue16 (a m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | f + 1, e => ((residue16 a m f (e / 16)) ^ 16 * a ^ (e % 16)) % m

theorem residue16_correct (a m f e : Nat) (bound : e < 16 ^ f) :
    residue16 a m f e = a ^ e % m := by
  induction f generalizing e with
  | zero =>
    have he : e = 0 := by simpa using bound
    subst e
    rfl
  | succ f ih =>
    have small : e / 16 < 16 ^ f := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      simpa only [Nat.pow_succ] using bound)
    rw [residue16, ih _ small]
    have hpow := Nat.pow_mod (a ^ (e / 16)) 16 m
    have he : (e / 16) * 16 + e % 16 = e := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod e 16
    calc
      ((a ^ (e / 16) % m) ^ 16 * a ^ (e % 16)) % m =
          (((a ^ (e / 16) % m) ^ 16 % m) * a ^ (e % 16)) % m :=
        (Nat.mod_mul_mod _ _ _).symm
      _ = (((a ^ (e / 16)) ^ 16 % m) * a ^ (e % 16)) % m := by rw [← hpow]
      _ = (a ^ ((e / 16) * 16 + e % 16)) % m := by
        rw [Nat.mod_mul_mod, Nat.pow_add, Nat.pow_mul]
      _ = a ^ e % m := by rw [he]

set_option maxRecDepth 4096 in
theorem first_fermat_gcd :
    Nat.gcd firstCofactor ((2 ^ (firstCofactor - 1) % firstCofactor) - 1) = 1 := by
  rw [← residue16_correct 2 firstCofactor 220 (firstCofactor - 1) (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 4096 in
theorem second_fermat_gcd :
    Nat.gcd secondCofactor ((2 ^ (secondCofactor - 1) % secondCofactor) - 1) = 1 := by
  rw [← residue16_correct 2 secondCofactor 245 (secondCofactor - 1) (by decide +kernel)]
  decide +kernel

#print axioms first_fermat_gcd
#print axioms second_fermat_gcd

end E1052Simultaneous
